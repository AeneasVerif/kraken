#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
"""Independent OpenCASCADE/FreeCAD 1.1.3 oracle for our unified B-Rep test JSONL IR."""
from __future__ import annotations

import json
import math
import os
import sys

import FreeCAD  # type: ignore
import Part  # type: ignore


def run_test_occt(rec: dict) -> dict:
    env: dict[str, Part.Shape] = {}
    for step in rec["ops"]:
        op = step["op"]
        out = step["out"]
        if op == "box":
            x, y, z = float(step["x"]), float(step["y"]), float(step["z"])
            dx, dy, dz = float(step["dx"]), float(step["dy"]), float(step["dz"])
            sh = Part.makeBox(dx, dy, dz, FreeCAD.Vector(x, y, z))
            env[out] = sh
        elif op == "prism":
            pts = [FreeCAD.Vector(float(p[0]), float(p[1]), float(p[2])) for p in step["pts3d"]]
            pts.append(pts[0])
            wire = Part.makePolygon(pts)
            face = Part.Face(wire)
            sh = face.extrude(FreeCAD.Vector(float(step["vx"]), float(step["vy"]), float(step["vz"])))
            env[out] = sh
        elif op == "extrude_holed":
            z0, z1 = float(step["z0"]), float(step["z1"])
            outer = [FreeCAD.Vector(float(p[0]), float(p[1]), z0) for p in step["outer"]]
            outer.append(outer[0])
            wires = [Part.makePolygon(outer)]
            for h in step.get("holes", []):
                hp = [FreeCAD.Vector(float(p[0]), float(p[1]), z0) for p in h]
                hp.append(hp[0])
                wires.append(Part.makePolygon(hp))
            face = Part.Face(wires)
            sh = face.extrude(FreeCAD.Vector(0.0, 0.0, z1 - z0))
            env[out] = sh
        elif op == "cylinder":
            r, h = float(step["r"]), float(step["h"])
            cx = float(step.get("cx", 0.0))
            cy = float(step.get("cy", 0.0))
            cz = float(step.get("cz", 0.0))
            ax = float(step.get("ax", 0.0))
            ay = float(step.get("ay", 0.0))
            az = float(step.get("az", 1.0))
            sh = Part.makeCylinder(r, h, FreeCAD.Vector(cx, cy, cz), FreeCAD.Vector(ax, ay, az))
            env[out] = sh
        elif op == "sphere":
            r = float(step["r"])
            cx = float(step.get("cx", 0.0))
            cy = float(step.get("cy", 0.0))
            cz = float(step.get("cz", 0.0))
            sh = Part.makeSphere(r, FreeCAD.Vector(cx, cy, cz))
            env[out] = sh
        elif op == "cone":
            r1, r2, h = float(step["r1"]), float(step["r2"]), float(step["h"])
            cx = float(step.get("cx", 0.0))
            cy = float(step.get("cy", 0.0))
            cz = float(step.get("cz", 0.0))
            sh = Part.makeCone(r1, r2, h, FreeCAD.Vector(cx, cy, cz))
            env[out] = sh
        elif op == "torus":
            rmaj, rmin = float(step["rmaj"]), float(step["rmin"])
            cx = float(step.get("cx", 0.0))
            cy = float(step.get("cy", 0.0))
            cz = float(step.get("cz", 0.0))
            sh = Part.makeTorus(rmaj, rmin, FreeCAD.Vector(cx, cy, cz))
            env[out] = sh
        elif op == "translate":
            sh = env[step["src"]].copy()
            sh.translate(FreeCAD.Vector(float(step["dx"]), float(step["dy"]), float(step["dz"])))
            env[out] = sh
        elif op == "rotate":
            sh = env[step["src"]].copy()
            sh.rotate(
                FreeCAD.Vector(float(step["px"]), float(step["py"]), float(step["pz"])),
                FreeCAD.Vector(float(step["ax"]), float(step["ay"]), float(step["az"])),
                float(step["deg"]),
            )
            env[out] = sh
        elif op == "mirror":
            sh = env[step["src"]].mirror(
                FreeCAD.Vector(float(step["px"]), float(step["py"]), float(step["pz"])),
                FreeCAD.Vector(float(step["nx"]), float(step["ny"]), float(step["nz"])),
            )
            env[out] = sh
        elif op == "scale":
            sh = env[step["src"]].copy()
            m = FreeCAD.Matrix()
            m.scale(float(step["sx"]), float(step["sy"]), float(step["sz"]))
            sh = sh.transformGeometry(m)
            env[out] = sh
        elif op == "chamfer_box":
            x, y, z = float(step["x"]), float(step["y"]), float(step["z"])
            dx, dy, dz = float(step["dx"]), float(step["dy"]), float(step["dz"])
            c = float(step["c"])
            sh = Part.makeBox(dx, dy, dz, FreeCAD.Vector(x, y, z))
            sh = sh.makeChamfer(c, sh.Edges)
            env[out] = sh
        elif op == "fillet_box":
            x, y, z = float(step["x"]), float(step["y"]), float(step["z"])
            dx, dy, dz = float(step["dx"]), float(step["dy"]), float(step["dz"])
            r = float(step["r"])
            sh = Part.makeBox(dx, dy, dz, FreeCAD.Vector(x, y, z))
            sh = sh.makeFillet(r, sh.Edges)
            env[out] = sh
        elif op == "union":
            env[out] = env[step["a"]].fuse(env[step["b"]])
        elif op == "diff":
            env[out] = env[step["a"]].cut(env[step["b"]])
        elif op == "inter":
            env[out] = env[step["a"]].common(env[step["b"]])
        else:
            return {"id": rec["id"], "occt_ok": False, "err": f"unknown_op:{op}"}

    res = env[rec["result"]]
    solids = res.Solids
    empty = (len(solids) == 0) or (abs(res.Volume) < 1e-9 and abs(res.Area) < 1e-9)
    if empty:
        bb = [0.0] * 6
        vol = 0.0
        area = 0.0
    else:
        try:
            b = res.optimalBoundingBox()
        except Exception:
            b = res.BoundBox
        bb = [b.XMin, b.YMin, b.ZMin, b.XMax, b.YMax, b.ZMax]
        vol = float(res.Volume)
        area = float(res.Area)
    return {
        "id": rec["id"],
        "occt_ok": True,
        "empty": empty,
        "volume": vol,
        "area": area,
        "bbox": bb,
        "n_solids": len(solids),
        "n_shells": len(res.Shells),
        "n_faces": len(res.Faces),
        "valid": bool(res.isValid()),
    }


def main() -> None:
    in_path = os.environ["ORACLE_IN"]
    out_path = os.environ["ORACLE_OUT"]
    n_ok = 0
    n_err = 0
    n_match_up = 0
    n_mismatch_up = 0
    mismatches = []
    with open(in_path) as rf, open(out_path, "w") as wf:
        for line in rf:
            rec = json.loads(line)
            try:
                out = run_test_occt(rec)
            except Exception as e:
                out = {"id": rec["id"], "occt_ok": False, "err": str(e)}
            if out["occt_ok"]:
                n_ok += 1
                up = rec.get("upstream_expected") or {}
                if up.get("surface_area") is not None:
                    exp_s = float(up["surface_area"])
                    tol = max(0.05, 0.01 * abs(exp_s))
                    if abs(out["area"] - exp_s) <= tol:
                        n_match_up += 1
                    else:
                        n_mismatch_up += 1
                        if len(mismatches) < 10:
                            mismatches.append((rec["id"], exp_s, out["area"]))
            else:
                n_err += 1
            wf.write(json.dumps(out) + "\n")
    print(f"ORACLE DONE: ok={n_ok} err={n_err} upstream_area_match={n_match_up} mismatch={n_mismatch_up}")
    if mismatches:
        print("Sample mismatches:", mismatches[:5])


main()
