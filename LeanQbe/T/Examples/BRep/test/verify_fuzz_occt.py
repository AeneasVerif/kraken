#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
OCCT 7.9.2 / FreeCAD 1.1.3 Differential Volume & BRepCheck/BOPCheck Oracle
for `brep_stateful_fuzzer` AP214 STEP Manifests.

Usage:
  PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd verify_fuzz_occt.py \
    --pass /tmp/phase2_fuzz/occt_manifest.json /tmp/phase2_fuzz/occt_report.json

For every `VERIFIED_OK` exported AP214 STEP model in `occt_manifest.json`:
  1. Loads STEP via `Part.read(path)` and checks non-null, `Faces > 0`, `Solids >= 1`,
     closed shells, and OCCT `BRepCheck_Analyzer` (`isValid()` & `check(False)`).
  2. Runs OCCT `BOPAlgo_ArgumentAnalyzer` (`check(True)`), enforcing strict `BOPCheck=OK`
     on planar models and `0 SelfIntersect` (only documented C0/curve-on-surface notices
     on curved models).
  3. Compares OCCT `shape.Volume` against LeanQbe `exact_vol`.
  4. When the trace JSON is a pure rational primitive CSG chain (`box`/`cyl`/`cone`/`sphere`
     with `union`/`intersect`/`diff`/`rdiff` in `Q`), independently builds the SAME CSG
     chain natively in OCCT/FreeCAD `Part` to differentially cross-check volume!
  5. Writes `occt_report.json` classifying mismatches cleanly as `OCCT_DIFF_MISMATCH`.
"""

from __future__ import annotations

import importlib.util
import json
import math
import os
import sys
from typing import Any, Dict, List, Optional, Set, Tuple


def _honor_dont_write_bytecode() -> None:
    if not os.environ.get("PYTHONDONTWRITEBYTECODE"):
        return
    sys.dont_write_bytecode = True
    try:
        pyc = importlib.util.cache_from_source(os.path.abspath(__file__))
        if os.path.isfile(pyc):
            os.remove(pyc)
        pcdir = os.path.dirname(pyc)
        if os.path.basename(pcdir) == "__pycache__" and os.path.isdir(pcdir):
            os.rmdir(pcdir)
    except OSError:
        pass


_honor_dont_write_bytecode()


def _import_freecad():
    try:
        import FreeCAD  # type: ignore
        import Part  # type: ignore
        return FreeCAD, Part
    except ImportError:
        for cand in ("/usr/lib/freecad-python3/lib", "/usr/lib/freecad/lib"):
            if os.path.isdir(cand) and cand not in sys.path:
                sys.path.insert(0, cand)
        import FreeCAD  # type: ignore
        import Part  # type: ignore
        return FreeCAD, Part


def _parse_args(argv: List[str]) -> Tuple[List[str], bool, bool]:
    base = os.path.basename(__file__)
    start = 1
    for i, tok in enumerate(argv):
        if os.path.basename(tok) == base:
            start = i + 1
            break
    pos: List[str] = []
    include_bugs = False
    show_help = False
    for t in argv[start:]:
        if t in ("--pass", "--"):
            continue
        if t == "--include-bugs":
            include_bugs = True
        elif t in ("-h", "--help"):
            show_help = True
        elif t.startswith("-"):
            raise ValueError(f"Unknown option: {t}")
        else:
            pos.append(t)
    return pos, include_bugs, show_help


def _json_opt_float(v: Optional[float]) -> Optional[float]:
    if v is None or not math.isfinite(v):
        return None
    return v


_BOP_HEADER_LINES = {"BOP check found the following errors:"}
_CURVED_CHORD_NOTICES = {
    "Error in Edge: BOPAlgo GeomAbs_C0",
    "Error in Edge: BOPAlgo_InvalidCurveOnSurface",
    "Error in Face: BOPAlgo_InvalidCurveOnSurface",
}


def _run_occt_check(shape: Any, run_bop: bool) -> Tuple[bool, str, Set[str]]:
    try:
        shape.check(run_bop)
        return True, "OK", set()
    except Exception as exc:
        raw = str(exc)
        classes: Set[str] = set()
        for line in raw.splitlines():
            s = line.strip()
            if not s or s in _BOP_HEADER_LINES:
                continue
            classes.add(s if s.startswith("Error in ") else f"UNEXPECTED:{s}")
        if not classes:
            classes.add("UNEXPECTED:<empty>")
        msg = " ".join(raw.split())
        if len(msg) > 180:
            msg = msg[:177] + "..."
        return False, msg, classes


def _rv_f(rv: Any) -> float:
    return float(rv[0]) / float(rv[1] if rv[1] else 1)


def _try_native_occt_csg(freecad_mod: Any, part_mod: Any, trace_path: str) -> Tuple[str, Optional[float]]:
    """Independently build simple Q-rational primitive CSG traces in OCCT for direct diff."""
    if not trace_path or not os.path.isfile(trace_path):
        return "SKIP", None
    try:
        with open(trace_path, "r", encoding="utf-8") as fh:
            tr = json.load(fh)
    except Exception:
        return "SKIP", None

    steps = tr.get("steps", [])
    if not steps:
        return "SKIP", None

    V = freecad_mod.Vector

    def make_prim(sp: Dict[str, Any]) -> Any:
        if sp.get("field", "Q") != "Q" or sp.get("rot_mode", 0) != 0 or sp.get("use_f64", False):
            return None
        k = sp.get("kind")
        if k == "box":
            x0, y0, z0 = _rv_f(sp["x0"]), _rv_f(sp["y0"]), _rv_f(sp["z0"])
            x1, y1, z1 = _rv_f(sp["x1"]), _rv_f(sp["y1"]), _rv_f(sp["z1"])
            if x1 <= x0 or y1 <= y0 or z1 <= z0:
                return None
            return part_mod.makeBox(x1 - x0, y1 - y0, z1 - z0, V(x0, y0, z0))
        if k == "cyl":
            cx, cy = _rv_f(sp["x0"]), _rv_f(sp["y0"])
            z0, z1, r = _rv_f(sp["z0"]), _rv_f(sp["z1"]), _rv_f(sp["r0"])
            if z1 <= z0 or r <= 0:
                return None
            return part_mod.makeCylinder(r, z1 - z0, V(cx, cy, z0))
        if k == "cone":
            cx, cy = _rv_f(sp["x0"]), _rv_f(sp["y0"])
            z0, z1 = _rv_f(sp["z0"]), _rv_f(sp["z1"])
            r0, r1 = _rv_f(sp["r0"]), _rv_f(sp["r1"])
            if z1 <= z0 or r0 < 0 or r1 < 0 or (r0 == 0 and r1 == 0):
                return None
            return part_mod.makeCone(r0, r1, z1 - z0, V(cx, cy, z0))
        if k == "sphere":
            cx, cy, cz, r = _rv_f(sp["x0"]), _rv_f(sp["y0"]), _rv_f(sp["z0"]), _rv_f(sp["r0"])
            if r <= 0:
                return None
            return part_mod.makeSphere(r, V(cx, cy, cz))
        return None

    acc = None
    try:
        for i, st in enumerate(steps):
            op = st.get("op")
            if i == 0 or op == "init":
                acc = make_prim(st.get("shape", {}))
                if acc is None:
                    return "SKIP", None
            elif op in ("union", "intersect", "diff", "rdiff"):
                rhs = make_prim(st.get("shape", {}))
                if rhs is None:
                    return "SKIP", None
                if op == "union":
                    acc = acc.fuse(rhs)
                elif op == "intersect":
                    acc = acc.common(rhs)
                elif op == "diff":
                    acc = acc.cut(rhs)
                else:
                    acc = rhs.cut(acc)
            else:
                return "SKIP", None
        if acc is None or acc.isNull():
            return "OCCT_NATIVE_NULL", None
        return "OK", float(acc.Volume)
    except Exception as exc:
        return f"OCCT_NATIVE_ERR:{str(exc)[:80]}", None


def main(argv: Optional[List[str]] = None) -> int:
    try:
        pos, include_bugs, show_help = _parse_args(sys.argv if argv is None else argv)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if show_help or not pos or len(pos) > 2:
        print("Usage: freecadcmd verify_fuzz_occt.py --pass [--include-bugs] <occt_manifest.json> [occt_report.json]")
        return 0 if show_help else 2

    manifest_path = pos[0]
    report_path = pos[1] if len(pos) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(manifest_path)), "occt_report.json"
    )
    only_verified = not include_bugs

    with open(manifest_path, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    cases = manifest.get("cases", [])

    freecad_mod, part_mod = _import_freecad()
    fc_ver = ".".join(str(x) for x in freecad_mod.Version()[:3])
    occ_ver = str(getattr(part_mod, "OCC_VERSION", "7.9.x"))
    print(f"=== FreeCAD {fc_ver} / OCCT {occ_ver} Fuzz Differential Oracle ({len(cases)} STEP entries) ===")

    checked = 0
    ok_cnt = 0
    mismatch_cnt = 0
    native_checked = 0
    native_match = 0
    native_occt_fail = 0
    results: List[Dict[str, Any]] = []

    for c in cases:
        cls = c.get("classification", "VERIFIED_OK")
        if only_verified and cls != "VERIFIED_OK":
            continue
        checked += 1
        name = c["name"]
        spath = c["step_path"]
        raw_exp_vol = c.get("exact_vol")
        exp_vol = float(raw_exp_vol) if raw_exp_vol is not None else float("nan")
        has_curved = bool(c.get("has_curved", False))
        tpath = c.get("trace_path", "")

        rec: Dict[str, Any] = {
            "name": name,
            "seed": c.get("seed"),
            "fuzzer_class": cls,
            "step_path": spath,
            "trace_path": tpath,
            "exact_vol": _json_opt_float(exp_vol),
            "has_curved": has_curved,
            "verdict": "OCCT_OK",
            "reasons": [],
        }

        if not os.path.isfile(spath) or os.path.getsize(spath) == 0:
            rec["verdict"] = "OCCT_DIFF_MISMATCH"
            rec["reasons"].append("STEP file missing or empty")
        else:
            try:
                shape = part_mod.read(spath)
            except Exception as exc:
                shape = None
                rec["verdict"] = "OCCT_DIFF_MISMATCH"
                rec["reasons"].append(f"Part.read raised: {exc}")

            if shape is None or shape.isNull():
                rec["verdict"] = "OCCT_DIFF_MISMATCH"
                if not rec["reasons"]:
                    rec["reasons"].append("Part.read returned Null shape")
            else:
                n_faces = len(shape.Faces)
                shells = list(shape.Shells)
                n_shells = len(shells)
                n_solids = len(shape.Solids)
                n_closed = sum(1 for sh in shells if sh.isClosed())
                is_valid = bool(shape.isValid())
                brep_ok, brep_msg, _ = _run_occt_check(shape, False)
                bop_ok, bop_msg, bop_classes = _run_occt_check(shape, True)
                try:
                    vol = float(shape.Volume)
                except Exception:
                    vol = float("nan")

                rec["occt_faces"] = n_faces
                rec["occt_shells"] = n_shells
                rec["occt_solids"] = n_solids
                rec["occt_closed"] = n_closed
                rec["occt_vol"] = _json_opt_float(vol)
                rec["brep_check"] = brep_msg
                rec["bop_check"] = bop_msg

                if n_faces <= 0:
                    rec["reasons"].append("Faces==0")
                if n_solids < 1:
                    rec["reasons"].append(f"Solids={n_solids}<1")
                if n_shells == 0 or n_closed < n_shells:
                    rec["reasons"].append(f"open shells ({n_closed}/{n_shells})")
                if not is_valid or not brep_ok:
                    rec["reasons"].append(f"BRepCheck={brep_msg}")
                bop_chord_only = (not bop_ok) and bool(bop_classes) and bop_classes.issubset(_CURVED_CHORD_NOTICES)
                if not bop_ok and not (has_curved and bop_chord_only):
                    rec["reasons"].append(f"BOPCheck={bop_msg}")

                if not math.isfinite(exp_vol) or exp_vol <= 0.0:
                    rec["reasons"].append(f"Non-positive/non-finite LeanQbe exact_vol={exp_vol}")
                if not math.isfinite(vol) or vol <= 0.0:
                    rec["reasons"].append(f"Non-positive/non-finite OCCT vol={vol}")
                elif math.isfinite(exp_vol) and exp_vol > 0.0:
                    vol_tol = max(0.03 * abs(exp_vol), 0.5) if has_curved else max(0.005 * abs(exp_vol), 0.05)
                    if abs(vol - exp_vol) > vol_tol:
                        rec["reasons"].append(f"Vol mismatch: occt={vol:.4f} vs leanqbe={exp_vol:.4f}")

                # Independent native OCCT CSG cross-check when applicable
                nst, nvol = _try_native_occt_csg(freecad_mod, part_mod, tpath)
                rec["native_occt_status"] = nst
                if nst == "OK" and nvol is not None:
                    native_checked += 1
                    rec["native_occt_vol"] = _json_opt_float(nvol)
                    if not math.isfinite(nvol) or nvol <= 0.0:
                        rec["reasons"].append(f"Non-positive/non-finite native OCCT vol={nvol}")
                    elif math.isfinite(exp_vol) and exp_vol > 0.0:
                        ntol = max(0.03 * max(abs(exp_vol), abs(nvol)), 0.5) if has_curved else max(0.005 * max(abs(exp_vol), abs(nvol)), 0.05)
                        if abs(nvol - exp_vol) <= ntol:
                            native_match += 1
                        else:
                            rec["reasons"].append(f"Native OCCT CSG vol diff: native={nvol:.4f} vs leanqbe={exp_vol:.4f}")
                elif nst.startswith("OCCT_NATIVE_"):
                    native_occt_fail += 1

                if rec["reasons"]:
                    rec["verdict"] = "OCCT_DIFF_MISMATCH"

        if rec["verdict"] == "OCCT_OK":
            ok_cnt += 1
        else:
            mismatch_cnt += 1
            print(f"[OCCT_DIFF_MISMATCH] {name:12s} | {'; '.join(rec['reasons'])} | trace={tpath}")
        results.append(rec)

    summary = {
        "freecad_version": fc_ver,
        "occt_version": occ_ver,
        "checked": checked,
        "OCCT_OK": ok_cnt,
        "OCCT_DIFF_MISMATCH": mismatch_cnt,
        "native_occt_csg_checked": native_checked,
        "native_occt_csg_match": native_match,
        "native_occt_csg_upstream_fail": native_occt_fail,
        "results": results,
    }
    with open(report_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2, allow_nan=False)
        fh.write("\n")

    print(
        f"=== OCCT Differential Summary: {ok_cnt}/{checked} OCCT_OK, "
        f"{mismatch_cnt} OCCT_DIFF_MISMATCH | "
        f"Native OCCT CSG: {native_match}/{native_checked} match ({native_occt_fail} upstream OCCT fails) ==="
    )
    print(f"  Report JSON -> {report_path}")
    if checked == 0:
        print("FAIL: 0 STEP cases checked (vacuous pass rejected)", file=sys.stderr)
        return 1
    return 0 if mismatch_cnt == 0 else 1


def _invoked_by_freecadcmd() -> bool:
    if "FreeCAD" not in sys.modules:
        return False
    base = os.path.basename(__file__)
    return any(os.path.basename(tok) == base for tok in sys.argv)


if __name__ == "__main__" or _invoked_by_freecadcmd():
    sys.exit(main())
