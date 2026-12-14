#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Tier-4 FreeCAD 1.1.3 / OpenCASCADE 7.9.2 STEP AP214 Verifier for BRep/Query.

Usage (single STEP file):
  /usr/bin/freecadcmd verify_step_freecad.py <step_path> <expected_shells> <min_vol> <max_vol>

Usage (multi-file JSON manifest):
  /usr/bin/freecadcmd verify_step_freecad.py --pass --manifest <manifest.json>
  /usr/bin/freecadcmd verify_step_freecad.py <manifest.json>
  VERIFY_STEP_MANIFEST=<manifest.json> /usr/bin/freecadcmd verify_step_freecad.py

Manifest JSON format (list of case objects, or {"cases": [...]}):
  [
    {
      "name": "demo_bracket",
      "step_path": "/tmp/.../demo_bracket.step",
      "expected_shells": 1,
      "min_vol": 1000.0,
      "max_vol": 2000.0
    }
  ]

Exits 0 iff every STEP file loads cleanly via Part.read(path), has Faces > 0,
Solids/Shells >= expected_shells, passes OCCT BRepCheck (shape.isValid()),
has closed shells, and has Volume within [min_vol, max_vol].
"""

from __future__ import annotations

import json
import math
import os
import sys
from typing import Any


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
                "Invoke with /usr/bin/freecadcmd verify_step_freecad.py ...",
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
        exp_shells = item.get("expected_shells", item.get("shells", 1))
        min_vol = item.get("min_vol", item.get("expected_min_vol"))
        max_vol = item.get("max_vol", item.get("expected_max_vol"))
        if min_vol is None or max_vol is None:
            raise ValueError(f"Manifest entry #{idx} missing 'min_vol'/'max_vol'")
        name = str(item.get("name") or os.path.basename(step_path))
        cases.append(
            {
                "name": name,
                "step_path": step_path,
                "expected_shells": int(exp_shells),
                "min_vol": float(min_vol),
                "max_vol": float(max_vol),
                "require_closed": bool(item.get("require_closed", True)),
            }
        )
    return cases


def parse_cases(args: list[str]) -> tuple[list[dict[str, Any]] | None, str | None]:
    env_manifest = os.environ.get("VERIFY_STEP_MANIFEST", "").strip()
    if not args and env_manifest:
        try:
            return _load_manifest(env_manifest), None
        except Exception as exc:
            return None, f"Failed to load VERIFY_STEP_MANIFEST={env_manifest}: {exc}"

    if not args or args[0] in ("-h", "--help"):
        return None, (
            "Usage:\n"
            "  freecadcmd verify_step_freecad.py <step_path> <expected_shells> <min_vol> <max_vol>\n"
            "  freecadcmd verify_step_freecad.py --pass --manifest <manifest.json>\n"
            "  freecadcmd verify_step_freecad.py <manifest.json>"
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
                "min_vol": min_vol,
                "max_vol": max_vol,
                "require_closed": True,
            }
        ], None

    return None, f"Unexpected arguments: {args!r} (expected 4 positional args or --manifest <json>)"


def _brep_check_status(shape: Any) -> str:
    """Return 'OK' or the exact OCCT BRepCheck_Analyzer error summary."""
    try:
        shape.check(False)
        return "OK"
    except Exception as exc:
        msg = " ".join(str(exc).split())
        return msg if msg else "BRepCheck failed"


def verify_one_step(part_mod: Any, case: dict[str, Any]) -> bool:
    name = case["name"]
    path = case["step_path"]
    exp_shells = int(case["expected_shells"])
    min_vol = float(case["min_vol"])
    max_vol = float(case["max_vol"])
    require_closed = bool(case.get("require_closed", True))

    if not os.path.isfile(path):
        print(f"[FAIL] {name:28s} | STEP file does not exist: {path}", file=sys.stderr)
        return False
    fsize = os.path.getsize(path)
    if fsize == 0:
        print(f"[FAIL] {name:28s} | STEP file is empty: {path}", file=sys.stderr)
        return False

    has_ap214_rep = False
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
        print(f"[FAIL] {name:28s} | Part.read('{path}') raised: {exc}", file=sys.stderr)
        return False

    if shape is None or shape.isNull():
        hint = (
            ""
            if has_ap214_rep
            else " (missing ADVANCED_BREP_SHAPE_REPRESENTATION / GEOMETRIC_REPRESENTATION_CONTEXT)"
        )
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
    brep_check = _brep_check_status(shape)

    try:
        vol = float(shape.Volume)
    except Exception:
        vol = float("nan")

    errors: list[str] = []
    if n_faces <= 0:
        errors.append("len(Faces)==0")
    if max(n_solids, n_shells) < exp_shells:
        errors.append(f"Solids={n_solids}/Shells={n_shells} < expected_shells={exp_shells}")
    if require_closed and (n_shells == 0 or n_closed < n_shells):
        errors.append(f"open shells ({n_closed}/{n_shells} closed)")
    if not is_valid:
        errors.append(f"isValid()==False (BRepCheck: {brep_check})")
    if not math.isfinite(vol) or vol < min_vol or vol > max_vol:
        errors.append(f"Volume={vol:.6g} outside [{min_vol:.6g}, {max_vol:.6g}]")

    if errors:
        print(
            f"[FAIL] {name:28s} | {'; '.join(errors)} "
            f"| ShapeType={shape.ShapeType} F={n_faces} Sh={n_shells} So={n_solids} "
            f"Closed={n_closed}/{n_shells} Valid={is_valid} Vol={vol:.6f}",
            file=sys.stderr,
        )
        return False

    print(
        f"[PASS] {name:28s} | ShapeType={shape.ShapeType:8s} F={n_faces:3d} "
        f"Sh={n_shells} So={n_solids} Closed={n_closed}/{n_shells} "
        f"Valid=True BRepCheck={brep_check} Vol={vol:.4f} in [{min_vol:.4f}, {max_vol:.4f}]"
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
    print(f"=== Tier-4 FreeCAD {fc_ver} / OpenCASCADE STEP AP214 Verification ({len(cases)} file(s)) ===")

    n_pass = 0
    for case in cases:
        if verify_one_step(part_mod, case):
            n_pass += 1

    print(f"=== Tier-4 FreeCAD STEP Summary: {n_pass}/{len(cases)} PASS ===")
    return 0 if n_pass == len(cases) else 1


def _invoked_by_freecadcmd() -> bool:
    if "FreeCAD" not in sys.modules:
        return False
    script_base = os.path.basename(__file__)
    return any(os.path.basename(tok) == script_base for tok in sys.argv)


if __name__ == "__main__" or _invoked_by_freecadcmd():
    sys.exit(main())
