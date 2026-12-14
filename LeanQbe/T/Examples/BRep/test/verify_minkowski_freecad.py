#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
FreeCAD 1.1.3 / OCCT 7.9 strict AP214 STEP verifier for `brep_minkowski`.

Verifies exported STEP solids with:
  1. Part.read(path) load and non-null check
  2. Strict OCCT BRepCheck_Analyzer (`shape.isValid()`) and BOPCheck (`shape.check(True)`)
  3. Closedness & validity of every Solid and Shell (`isValid()`, `isClosed()`, `Volume > 0`)
  4. Exact volume comparison within `rel_tol`, plus solid/shell/face/tolerance assertions

Usage (via `freecadcmd` or `python3` with FreeCAD libs):
  freecadcmd verify_minkowski_freecad.py <manifest.json | step_dir | file.step ...>
  freecadcmd verify_minkowski_freecad.py --pass --manifest <manifest.json>
  freecadcmd verify_minkowski_freecad.py --pass --step <file.step> <expected_vol> [rel_tol]
"""

from __future__ import annotations

import json
import math
import os
import sys
from typing import Any, Dict, List, Optional, Tuple


def _import_part() -> Any:
    """Import FreeCAD Part module (works under both `freecadcmd` and `python3`)."""
    try:
        import Part  # type: ignore
        return Part
    except ImportError:
        for cand in (
            "/usr/lib/freecad-python3/lib",
            "/usr/lib/freecad/lib",
            "/usr/lib64/freecad/lib",
        ):
            if os.path.isdir(cand) and cand not in sys.path:
                sys.path.append(cand)
        import FreeCAD  # type: ignore  # noqa: F401
        import Part  # type: ignore
        return Part


def _extract_user_args(argv: List[str]) -> List[str]:
    """Strip freecadcmd launcher binary, script path, and `--pass` / `--` separators."""
    start = 1
    if len(argv) >= 2 and os.path.basename(argv[0]).lower().startswith("freecad"):
        for idx in range(1, len(argv)):
            if argv[idx].endswith(".py"):
                start = idx + 1
                break
    raw = argv[start:]
    cleaned: List[str] = []
    for tok in raw:
        if tok in ("--pass", "--"):
            continue
        cleaned.append(tok)
    return cleaned


def _load_manifest(manifest_path: str) -> List[Dict[str, Any]]:
    base_dir = os.path.dirname(os.path.abspath(manifest_path))
    with open(manifest_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    if isinstance(data, dict) and "cases" in data:
        entries = data["cases"]
    elif isinstance(data, list):
        entries = data
    else:
        raise ValueError(f"Manifest {manifest_path} must be a JSON list or object with 'cases'")

    cases: List[Dict[str, Any]] = []
    for i, item in enumerate(entries):
        if not isinstance(item, dict) or "path" not in item:
            raise ValueError(f"Manifest entry #{i} missing required 'path' field")
        p = str(item["path"])
        if not os.path.isabs(p):
            p = os.path.normpath(os.path.join(base_dir, p))
        case = dict(item)
        case["path"] = p
        case.setdefault("name", os.path.splitext(os.path.basename(p))[0])
        cases.append(case)
    return cases


def _parse_cases(args: List[str]) -> Tuple[List[Dict[str, Any]], float, bool]:
    cases: List[Dict[str, Any]] = []
    default_rel_tol = 1e-3
    default_bop = True
    i = 0
    while i < len(args):
        tok = args[i]
        if tok in ("--manifest", "-m"):
            if i + 1 >= len(args):
                raise ValueError("--manifest requires a JSON file path")
            cases.extend(_load_manifest(args[i + 1]))
            i += 2
        elif tok == "--rel-tol":
            if i + 1 >= len(args):
                raise ValueError("--rel-tol requires a float")
            default_rel_tol = float(args[i + 1])
            i += 2
        elif tok == "--no-bop":
            default_bop = False
            i += 1
        elif tok == "--step":
            if i + 2 >= len(args):
                raise ValueError("--step requires <path> <expected_vol> [rel_tol]")
            step_path = args[i + 1]
            exp_vol = float(args[i + 2])
            step_tol = default_rel_tol
            adv = 3
            if i + 3 < len(args) and not args[i + 3].startswith("-"):
                try:
                    step_tol = float(args[i + 3])
                    adv = 4
                except ValueError:
                    pass
            cases.append({
                "name": os.path.splitext(os.path.basename(step_path))[0],
                "path": os.path.abspath(step_path),
                "expected_volume": exp_vol,
                "rel_tol": step_tol,
            })
            i += adv
        elif tok in ("--help", "-h"):
            print(__doc__ or "")
            sys.exit(0)
        elif os.path.isdir(tok):
            for fname in sorted(os.listdir(tok)):
                if fname.lower().endswith((".step", ".stp")):
                    fp = os.path.abspath(os.path.join(tok, fname))
                    cases.append({
                        "name": os.path.splitext(fname)[0],
                        "path": fp,
                    })
            i += 1
        elif tok.lower().endswith(".json"):
            cases.extend(_load_manifest(tok))
            i += 1
        elif tok.lower().endswith((".step", ".stp")):
            cases.append({
                "name": os.path.splitext(os.path.basename(tok))[0],
                "path": os.path.abspath(tok),
            })
            i += 1
        else:
            raise ValueError(f"Unrecognized argument: {tok}")
    return cases, default_rel_tol, default_bop


def _verify_one(Part: Any, case: Dict[str, Any], default_rel_tol: float, default_bop: bool) -> Dict[str, Any]:
    name = str(case.get("name", "unnamed"))
    path = str(case["path"])
    exp_vol: Optional[float] = case.get("expected_volume")
    rel_tol = float(case.get("rel_tol", default_rel_tol))
    exp_solids: Optional[int] = case.get("expected_solids")
    exp_shells: Optional[int] = case.get("expected_shells")
    exp_faces: Optional[int] = case.get("expected_faces")
    max_geom_tol: Optional[float] = case.get("max_geom_tol")
    run_bop = bool(case.get("bop_check", default_bop))

    res: Dict[str, Any] = {
        "name": name,
        "path": path,
        "ok": False,
        "brep_ok": False,
        "bop_ok": False,
        "solids": 0,
        "shells": 0,
        "faces": 0,
        "volume": float("nan"),
        "expected_volume": exp_vol,
        "rel_err": None,
        "max_tol": float("nan"),
        "errors": [],
    }
    errs: List[str] = res["errors"]

    if not os.path.isfile(path) or os.path.getsize(path) == 0:
        errs.append(f"Missing or empty STEP file: {path}")
        return res

    try:
        shape = Part.read(path)
    except Exception as exc:
        errs.append(f"Part.read failed: {exc}")
        return res

    if shape.isNull():
        errs.append("Loaded shape is null")
        return res

    res["solids"] = len(shape.Solids)
    res["shells"] = len(shape.Shells)
    res["faces"] = len(shape.Faces)
    res["volume"] = float(shape.Volume)

    tols: List[float] = []
    for e in shape.Edges:
        tols.append(float(e.Tolerance))
    for v in shape.Vertexes:
        tols.append(float(v.Tolerance))
    for f in shape.Faces:
        tols.append(float(f.Tolerance))
    res["max_tol"] = max(tols) if tols else 0.0

    # 1. BRepCheck_Analyzer validity
    is_valid = bool(shape.isValid())
    res["brep_ok"] = is_valid
    if not is_valid:
        errs.append("shape.isValid() == False")

    # 2. Strict BRepCheck + BOPCheck via shape.check(run_bop)
    try:
        chk_out = shape.check(run_bop)
        if chk_out is not None and str(chk_out).strip():
            errs.append(f"shape.check({run_bop}) reported: {str(chk_out).splitlines()[0]}")
        else:
            res["bop_ok"] = True
    except Exception as exc:
        msg_lines = [ln.strip() for ln in str(exc).splitlines() if ln.strip()]
        summary = " | ".join(msg_lines[:3]) if msg_lines else repr(exc)
        errs.append(f"shape.check({run_bop}) failed: {summary}")

    # 3. Solid & Shell closedness + positivity
    if len(shape.Solids) == 0:
        errs.append(f"No solids found (ShapeType={shape.ShapeType}, Shells={len(shape.Shells)})")
    for idx, sol in enumerate(shape.Solids):
        if not sol.isValid():
            errs.append(f"Solid[{idx}].isValid() == False")
        if not sol.isClosed():
            errs.append(f"Solid[{idx}].isClosed() == False")
        if not (sol.Volume > 0.0) or not math.isfinite(sol.Volume):
            errs.append(f"Solid[{idx}].Volume={sol.Volume} <= 0")
    for idx, sh in enumerate(shape.Shells):
        if not sh.isValid():
            errs.append(f"Shell[{idx}].isValid() == False")
        if not sh.isClosed():
            errs.append(f"Shell[{idx}].isClosed() == False")

    if not (res["volume"] > 0.0) or not math.isfinite(res["volume"]):
        errs.append(f"Total shape.Volume={res['volume']} <= 0")

    # 4. Expected volume check
    if exp_vol is not None:
        denom = max(abs(float(exp_vol)), 1e-12)
        rel_err = abs(res["volume"] - float(exp_vol)) / denom
        res["rel_err"] = rel_err
        if rel_err > rel_tol:
            errs.append(
                f"Volume mismatch: got {res['volume']:.9g}, expected {float(exp_vol):.9g} "
                f"(rel_err={rel_err:.3e} > tol={rel_tol:.3e})"
            )

    # 5. Optional topology counts & tolerance cap
    if exp_solids is not None and res["solids"] != int(exp_solids):
        errs.append(f"Solids mismatch: got {res['solids']}, expected {int(exp_solids)}")
    if exp_shells is not None and res["shells"] != int(exp_shells):
        errs.append(f"Shells mismatch: got {res['shells']}, expected {int(exp_shells)}")
    if exp_faces is not None and res["faces"] != int(exp_faces):
        errs.append(f"Faces mismatch: got {res['faces']}, expected {int(exp_faces)}")
    if max_geom_tol is not None and res["max_tol"] > float(max_geom_tol):
        errs.append(f"Max OCCT tol {res['max_tol']:.3e} > limit {float(max_geom_tol):.3e}")

    res["ok"] = (len(errs) == 0)
    return res


def _print_table(results: List[Dict[str, Any]]) -> None:
    hdr = (
        f"{'Case':<26} {'Status':<6} {'Check':<7} {'Sol':>3} {'Shl':>3} {'Fac':>4} "
        f"{'Volume':>14} {'Expected':>14} {'RelErr':>10} {'MaxTol':>9}"
    )
    sep = "-" * len(hdr)
    print(sep)
    print(hdr)
    print(sep)
    for r in results:
        status = "PASS" if r["ok"] else "FAIL"
        chk = "OK" if (r["brep_ok"] and r["bop_ok"]) else "ERR"
        vol_s = f"{r['volume']:.6f}" if math.isfinite(r["volume"]) else "NaN"
        exp_s = f"{float(r['expected_volume']):.6f}" if r["expected_volume"] is not None else "-"
        err_s = f"{r['rel_err']:.2e}" if r["rel_err"] is not None else "-"
        tol_s = f"{r['max_tol']:.2e}" if math.isfinite(r["max_tol"]) else "NaN"
        print(
            f"{r['name'][:26]:<26} {status:<6} {chk:<7} {r['solids']:>3d} {r['shells']:>3d} "
            f"{r['faces']:>4d} {vol_s:>14} {exp_s:>14} {err_s:>10} {tol_s:>9}"
        )
        for msg in r["errors"]:
            print(f"    -> {msg}")
    print(sep)
    n_pass = sum(1 for r in results if r["ok"])
    print(f"Summary: {n_pass}/{len(results)} STEP models passed OCCT BRepCheck + topology + volume verification.")


def main() -> int:
    user_args = _extract_user_args(sys.argv)
    if not user_args:
        env_manifest = os.environ.get("FREECAD_STEP_MANIFEST", "").strip()
        if env_manifest:
            user_args = ["--manifest", env_manifest]
        else:
            print("Usage: freecadcmd verify_minkowski_freecad.py <manifest.json | dir | file.step ...>",
                  file=sys.stderr)
            return 2

    try:
        cases, default_rel_tol, default_bop = _parse_cases(user_args)
    except Exception as exc:
        print(f"Argument error: {exc}", file=sys.stderr)
        return 2

    if not cases:
        print("No STEP files found to verify.", file=sys.stderr)
        return 2

    Part = _import_part()
    results = [_verify_one(Part, c, default_rel_tol, default_bop) for c in cases]
    _print_table(results)
    return 0 if all(r["ok"] for r in results) else 1


def _is_freecad_cli_entrypoint() -> bool:
    if len(sys.argv) < 2:
        return False
    exe = os.path.basename(sys.argv[0]).lower()
    if not exe.startswith("freecad"):
        return False
    this_base = os.path.basename(__file__) if "__file__" in globals() else "verify_minkowski_freecad.py"
    return any(os.path.basename(a) == this_base for a in sys.argv[1:])


if __name__ == "__main__" or _is_freecad_cli_entrypoint():
    sys.exit(main())
