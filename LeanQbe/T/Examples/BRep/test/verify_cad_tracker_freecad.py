#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
FreeCAD 1.1.3 / OpenCASCADE BRepCheck + BOPCheck + Analytical Volume Verifier
for the CAD Issue-Tracker Regression Suite (T44-T59).

Usage (manifest JSON):
  PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd verify_cad_tracker_freecad.py --pass --manifest /tmp/cad_tracker_step/manifest.json
  PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd verify_cad_tracker_freecad.py /tmp/cad_tracker_step/manifest.json
  PYTHONDONTWRITEBYTECODE=1 CAD_TRACKER_STEP_MANIFEST=/tmp/cad_tracker_step/manifest.json \
    /usr/bin/freecadcmd verify_cad_tracker_freecad.py

Usage (single STEP file):
  PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd verify_cad_tracker_freecad.py <step_path> <expected_shells> <min_vol> <max_vol>

Exits 0 iff every exported AP214 STEP file:
  1. Loads cleanly via Part.read(path) into a non-null shape with Faces > 0;
  2. Has all shells closed, exact shell count == expected_shells, and Solids >= 1;
  3. Passes OCCT BRepCheck_Analyzer (shape.isValid() and shape.check(False) == OK);
  4. Passes OCCT BOPAlgo_ArgumentAnalyzer (shape.check(True) == OK), subject to manifest flags:
       - require_bop_check (default true): enforces BOPCheck (set false only for documented
         boundary cases such as sub-sagitta gap T45b and 0D pinch vertex T46b, which still
         enforce BRepCheck=OK, exact shell count, closedness, and volume).
       - allow_polyline_c0 (default false): for curved-edge STEP files exported with
         piecewise-linear POLYLINE edges, permits ONLY OCCT's expected chord-approximation
         notices ("Error in Edge: BOPAlgo GeomAbs_C0", "Error in Edge: BOPAlgo_InvalidCurveOnSurface",
         and "Error in Face: BOPAlgo_InvalidCurveOnSurface") while failing closed on any
         SelfIntersect or unexpected/unrecognized OCCT error line.
  5. Matches the closed-form analytical volume within [min_vol, max_vol].
"""

from __future__ import annotations

import importlib.util
import json
import math
import os
import sys
from typing import Any


def _honor_dont_write_bytecode() -> None:
    """Honor PYTHONDONTWRITEBYTECODE even under embedded freecadcmd (which ignores it at startup)."""
    if not os.environ.get("PYTHONDONTWRITEBYTECODE"):
        return
    sys.dont_write_bytecode = True
    try:
        pyc_path = importlib.util.cache_from_source(os.path.abspath(__file__))
        if os.path.isfile(pyc_path):
            os.remove(pyc_path)
        pycache_dir = os.path.dirname(pyc_path)
        if os.path.basename(pycache_dir) == "__pycache__" and os.path.isdir(pycache_dir):
            os.rmdir(pycache_dir)
    except OSError:
        pass


_honor_dont_write_bytecode()


def _ensure_freecad_part():
    try:
        import FreeCAD  # type: ignore
        import Part  # type: ignore
        return FreeCAD, Part
    except ImportError:
        for cand in (
            "/usr/lib/freecad-python3/lib",
            "/usr/lib/freecad/lib",
            "/usr/local/lib/freecad/lib",
        ):
            if os.path.isdir(cand) and cand not in sys.path:
                sys.path.insert(0, cand)
        try:
            import FreeCAD  # type: ignore
            import Part  # type: ignore
            return FreeCAD, Part
        except ImportError as exc:
            print(
                f"[FAIL] Could not import FreeCAD/Part ({exc}). "
                "Invoke with PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd verify_cad_tracker_freecad.py ...",
                file=sys.stderr,
            )
            return None, None


def extract_cli_args(argv: list[str]) -> list[str]:
    """Extract arguments belonging to this script under both freecadcmd and python3."""
    script_base = os.path.basename(__file__)
    script_real = os.path.realpath(__file__)
    start = 1
    for idx, tok in enumerate(argv):
        if os.path.basename(tok) == script_base:
            start = idx + 1
            break
        if idx > 0 and os.path.exists(tok) and os.path.realpath(tok) == script_real:
            start = idx + 1
            break
    args = list(argv[start:])
    while args and args[0] in ("--pass", "--"):
        args.pop(0)
    return args


def _load_manifest(manifest_path: str) -> list[dict[str, Any]]:
    with open(manifest_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    if isinstance(data, list):
        raw_cases = data
    elif isinstance(data, dict):
        raw_cases = data.get("cases") or data.get("entries") or data.get("files")
        if not isinstance(raw_cases, list):
            raise ValueError("Manifest object must contain a 'cases' list")
    else:
        raise ValueError("Manifest JSON must be a list or an object with 'cases'")

    base_dir = os.path.dirname(os.path.abspath(manifest_path))
    cases: list[dict[str, Any]] = []
    for idx, item in enumerate(raw_cases):
        if not isinstance(item, dict):
            raise ValueError(f"Manifest entry #{idx} is not a JSON object")
        step_path = item.get("step_path") or item.get("path") or item.get("step")
        if not isinstance(step_path, str) or not step_path:
            raise ValueError(f"Manifest entry #{idx} missing 'step_path'")
        if not os.path.isabs(step_path):
            step_path = os.path.join(base_dir, step_path)
        exp_shells = int(item.get("expected_shells", item.get("shells", 1)))
        exp_vol = item.get("expected_vol")
        min_vol = item.get("min_vol", item.get("expected_min_vol"))
        max_vol = item.get("max_vol", item.get("expected_max_vol"))
        if min_vol is None or max_vol is None:
            if exp_vol is None:
                raise ValueError(f"Manifest entry #{idx} missing 'min_vol'/'max_vol'")
            tol = float(item.get("vol_tol", max(1e-2, 0.005 * abs(float(exp_vol)))))
            min_vol = float(exp_vol) - tol
            max_vol = float(exp_vol) + tol
        name = str(item.get("name") or os.path.basename(step_path))
        cases.append(
            {
                "name": name,
                "step_path": step_path,
                "expected_shells": exp_shells,
                "expected_vol": float(exp_vol) if exp_vol is not None else 0.5 * (float(min_vol) + float(max_vol)),
                "min_vol": float(min_vol),
                "max_vol": float(max_vol),
                "require_closed": bool(item.get("require_closed", True)),
                "require_bop_check": bool(item.get("require_bop_check", True)),
                "allow_polyline_c0": bool(item.get("allow_polyline_c0", False)),
                "note": str(item.get("note", "")),
            }
        )
    return cases


def parse_cases(args: list[str]) -> tuple[list[dict[str, Any]] | None, str | None]:
    env_manifest = os.environ.get("CAD_TRACKER_STEP_MANIFEST", "").strip()
    if not args and env_manifest:
        try:
            return _load_manifest(env_manifest), None
        except Exception as exc:
            return None, f"Failed to load CAD_TRACKER_STEP_MANIFEST={env_manifest}: {exc}"

    if not args or args[0] in ("-h", "--help"):
        return None, (
            "Usage:\n"
            "  PYTHONDONTWRITEBYTECODE=1 freecadcmd verify_cad_tracker_freecad.py <step_path> <expected_shells> <min_vol> <max_vol>\n"
            "  PYTHONDONTWRITEBYTECODE=1 freecadcmd verify_cad_tracker_freecad.py --pass --manifest <manifest.json>\n"
            "  PYTHONDONTWRITEBYTECODE=1 freecadcmd verify_cad_tracker_freecad.py <manifest.json>"
        )

    if args[0] == "--manifest":
        if len(args) != 2:
            return None, "Expected exactly one path after --manifest"
        try:
            return _load_manifest(args[1]), None
        except Exception as exc:
            return None, f"Failed to load manifest '{args[1]}': {exc}"

    if len(args) == 1 and args[0].endswith(".json"):
        try:
            return _load_manifest(args[0]), None
        except Exception as exc:
            return None, f"Failed to load manifest '{args[0]}': {exc}"

    if len(args) == 4:
        step_path = args[0]
        try:
            exp_shells = int(args[1])
            min_vol = float(args[2])
            max_vol = float(args[3])
        except ValueError as exc:
            return None, f"Invalid numeric argument: {exc}"
        return [
            {
                "name": os.path.basename(step_path),
                "step_path": step_path,
                "expected_shells": exp_shells,
                "expected_vol": 0.5 * (min_vol + max_vol),
                "min_vol": min_vol,
                "max_vol": max_vol,
                "require_closed": True,
                "require_bop_check": True,
                "allow_polyline_c0": False,
                "note": "",
            }
        ], None

    return None, f"Unexpected arguments: {args!r}"


_BOP_HEADER_LINES = {
    "BOP check found the following errors:",
}


def _run_check(shape: Any, run_bop: bool) -> tuple[bool, str, set[str]]:
    """Run OCCT BRepCheck (run_bop=False) or BRepCheck+BOPCheck (run_bop=True)."""
    try:
        shape.check(run_bop)
        return True, "OK", set()
    except Exception as exc:
        raw = str(exc)
        err_classes: set[str] = set()
        for line in raw.splitlines():
            s = line.strip()
            if not s or s in _BOP_HEADER_LINES:
                continue
            if s.startswith("Error in "):
                err_classes.add(s)
            else:
                err_classes.add(f"UNEXPECTED:{s}")
        if not err_classes:
            err_classes.add("UNEXPECTED:<empty>")
        msg = " ".join(raw.split())
        if len(msg) > 180:
            msg = msg[:177] + "..."
        return False, (msg if msg else ("BOPCheck failed" if run_bop else "BRepCheck failed")), err_classes


_POLYLINE_C0_ALLOWED = {
    "Error in Edge: BOPAlgo GeomAbs_C0",
    "Error in Edge: BOPAlgo_InvalidCurveOnSurface",
    "Error in Face: BOPAlgo_InvalidCurveOnSurface",
}


def verify_one_step(part_mod: Any, case: dict[str, Any]) -> bool:
    name = case["name"]
    path = case["step_path"]
    exp_shells = int(case["expected_shells"])
    exp_vol = float(case["expected_vol"])
    min_vol = float(case["min_vol"])
    max_vol = float(case["max_vol"])
    require_closed = bool(case.get("require_closed", True))
    require_bop = bool(case.get("require_bop_check", True))
    allow_poly_c0 = bool(case.get("allow_polyline_c0", False))

    if not os.path.isfile(path):
        print(f"[FAIL] {name:28s} | STEP file missing: {path}", file=sys.stderr)
        return False
    if os.path.getsize(path) == 0:
        print(f"[FAIL] {name:28s} | STEP file is empty: {path}", file=sys.stderr)
        return False

    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            content = fh.read()
        has_ap214_rep = "ADVANCED_BREP_SHAPE_REPRESENTATION" in content
    except OSError as exc:
        print(f"[FAIL] {name:28s} | Could not read STEP file: {exc}", file=sys.stderr)
        return False

    try:
        shape = part_mod.read(path)
    except Exception as exc:
        print(f"[FAIL] {name:28s} | Part.read raised: {exc}", file=sys.stderr)
        return False

    if shape is None or shape.isNull():
        hint = "" if has_ap214_rep else " (missing ADVANCED_BREP_SHAPE_REPRESENTATION)"
        print(f"[FAIL] {name:28s} | Part.read returned Null shape{hint}", file=sys.stderr)
        return False

    faces = list(shape.Faces)
    shells = list(shape.Shells)
    solids = list(shape.Solids)
    n_faces = len(faces)
    n_shells = len(shells)
    n_solids = len(solids)
    n_closed = sum(1 for sh in shells if sh.isClosed())
    is_valid = bool(shape.isValid())
    brep_ok, brep_msg, _ = _run_check(shape, False)
    bop_ok, bop_msg, bop_classes = _run_check(shape, True)

    try:
        vol = float(shape.Volume)
    except Exception:
        vol = float("nan")

    rel_err = abs(vol - exp_vol) / max(1.0, abs(exp_vol)) if math.isfinite(vol) else float("nan")

    bop_only_poly_c0 = (not bop_ok) and bool(bop_classes) and bop_classes.issubset(_POLYLINE_C0_ALLOWED)

    errors: list[str] = []
    if not has_ap214_rep:
        errors.append("missing ADVANCED_BREP_SHAPE_REPRESENTATION")
    if n_faces <= 0:
        errors.append("len(Faces)==0")
    if n_shells != exp_shells:
        errors.append(f"Shells={n_shells} != expected_shells={exp_shells}")
    if n_solids < 1:
        errors.append(f"Solids={n_solids} < 1")
    if require_closed and (n_shells == 0 or n_closed < n_shells):
        errors.append(f"open shells ({n_closed}/{n_shells} closed)")
    if not is_valid or not brep_ok:
        errors.append(f"BRepCheck={brep_msg}")
    if require_bop and not bop_ok:
        if not (allow_poly_c0 and bop_only_poly_c0):
            errors.append(f"BOPCheck={bop_msg}")
    if not math.isfinite(vol) or vol < min_vol or vol > max_vol:
        errors.append(f"Volume={vol:.6f} outside [{min_vol:.6f}, {max_vol:.6f}]")

    if errors:
        print(
            f"[FAIL] {name:28s} | {'; '.join(errors)} "
            f"| Type={shape.ShapeType} F={n_faces} Sh={n_shells} So={n_solids} "
            f"Closed={n_closed}/{n_shells} Valid={is_valid} Vol={vol:.6f}",
            file=sys.stderr,
        )
        return False

    if bop_ok:
        bop_label = "OK"
    elif bop_only_poly_c0:
        bop_label = "0-SelfInt(C0-POLYLINE)"
    else:
        bop_label = f"NOTE({','.join(sorted(bop_classes))})"
    print(
        f"[PASS] {name:28s} | Type={shape.ShapeType:8s} F={n_faces:3d} "
        f"Sh={n_shells} So={n_solids} Closed={n_closed}/{n_shells} "
        f"BRepCheck={brep_msg} BOPCheck={bop_label:22s} "
        f"Vol={vol:11.4f} (exp={exp_vol:11.4f}, err={rel_err:.2e})"
    )
    return True


def main(argv: list[str] | None = None) -> int:
    args = extract_cli_args(sys.argv if argv is None else argv)
    cases, err = parse_cases(args)
    if err is not None or cases is None:
        print(err or "Invalid arguments", file=sys.stderr)
        return 2
    if not cases:
        print("[FAIL] Empty manifest (0 STEP cases to verify)", file=sys.stderr)
        return 2

    freecad_mod, part_mod = _ensure_freecad_part()
    if freecad_mod is None or part_mod is None:
        return 2

    fc_ver = ".".join(str(x) for x in freecad_mod.Version()[:3])
    print(
        f"=== FreeCAD {fc_ver} / OpenCASCADE BRepCheck + BOPCheck STEP Verification "
        f"({len(cases)} file(s)) ==="
    )

    n_pass = 0
    for case in cases:
        if verify_one_step(part_mod, case):
            n_pass += 1

    print(f"=== FreeCAD CAD-Tracker STEP Summary: {n_pass}/{len(cases)} PASS ===")
    return 0 if n_pass == len(cases) else 1


def _invoked_by_freecadcmd() -> bool:
    if "FreeCAD" not in sys.modules:
        return False
    script_base = os.path.basename(__file__)
    return any(os.path.basename(tok) == script_base for tok in sys.argv)


if __name__ == "__main__" or _invoked_by_freecadcmd():
    sys.exit(main())
