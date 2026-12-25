#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
"""Multi-CAD upstream B-Rep test harvester (build123d, CadQuery, FreeCAD, OpenSCAD, Manifold, Truck).

Every emitted test carries exact upstream repo, commit SHA, file path, and test function/case name.
"""
from __future__ import annotations

import ast
import json
import math
import os
import re
from typing import Any

SCR = os.environ.get("CAD_CONFORMANCE_DIR", "/tmp/leanqbe_cad_conformance")
REPOS = os.path.join(SCR, "repos")


# ---------------------------------------------------------------------------
# Helpers for constant numeric / tuple evaluation from Python AST
# ---------------------------------------------------------------------------
def eval_py_const(node: ast.AST, env: dict[str, Any]) -> Any:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (int, float, bool, str)):
            return node.value
        raise ValueError("const")
    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        if node.id == "pi":
            return math.pi
        raise ValueError(f"name:{node.id}")
    if isinstance(node, ast.Attribute):
        if isinstance(node.value, ast.Name) and node.value.id == "math":
            if node.attr == "pi":
                return math.pi
            if node.attr == "sqrt":
                return math.sqrt
        if isinstance(node.value, ast.Name) and node.value.id == "Align":
            return f"Align.{node.attr}"
        if isinstance(node.value, ast.Name) and node.value.id == "Mode":
            return f"Mode.{node.attr}"
        raise ValueError("attr")
    if isinstance(node, ast.UnaryOp):
        v = eval_py_const(node.operand, env)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        raise ValueError("unary")
    if isinstance(node, ast.BinOp):
        a = eval_py_const(node.left, env)
        b = eval_py_const(node.right, env)
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        if isinstance(node.op, ast.Div):
            return a / b
        if isinstance(node.op, ast.Pow):
            return a ** b
        raise ValueError("binop")
    if isinstance(node, (ast.Tuple, ast.List)):
        return [eval_py_const(e, env) for e in node.elts]
    if isinstance(node, ast.Call):
        fn = node.func
        if isinstance(fn, ast.Name) and fn.id in ("Vector", "Vec", "gp_Pnt"):
            vals = [float(eval_py_const(a, env)) for a in node.args]
            while len(vals) < 3:
                vals.append(0.0)
            return vals[:3]
        if isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name) and fn.value.id in ("FreeCAD", "App", "Base") and fn.attr == "Vector":
            vals = [float(eval_py_const(a, env)) for a in node.args]
            while len(vals) < 3:
                vals.append(0.0)
            return vals[:3]
        if isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name) and fn.value.id == "math" and fn.attr == "sqrt":
            return math.sqrt(float(eval_py_const(node.args[0], env)))
        if isinstance(fn, ast.Name) and fn.id == "float":
            return float(eval_py_const(node.args[0], env))
        raise ValueError("call")
    raise ValueError("expr")


def _align_offset(length: float, al: str) -> float:
    if al == "Align.MIN":
        return 0.0
    if al == "Align.MAX":
        return -length
    return -0.5 * length  # Align.CENTER default


# ---------------------------------------------------------------------------
# 1. build123d Harvester (gumyr/build123d)
# ---------------------------------------------------------------------------
def harvest_build123d() -> list[dict[str, Any]]:
    root = os.path.join(REPOS, "build123d/tests")
    sha = "a57e0e9de57b"
    out: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    def build_expr(node: ast.AST, ops: list[dict[str, Any]], env: dict[str, Any], shapes: dict[str, str], ctr: list[int]) -> tuple[str | None, bool]:
        """Returns (shape_var_name, has_curved) or (None, False)."""
        def fresh() -> str:
            ctr[0] += 1
            return f"s{ctr[0]}"

        if isinstance(node, ast.Name) and node.id in shapes:
            return shapes[node.id], False

        # BinOp: Pos/Rot * shape, shape + shape, shape - shape, shape & shape
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Mult):
                # Check Pos(...) * shape or Rot(...) * shape
                if isinstance(node.left, ast.Call) and isinstance(node.left.func, ast.Name) and node.left.func.id in ("Pos", "Rot"):
                    rhs, hc = build_expr(node.right, ops, env, shapes, ctr)
                    if rhs is None:
                        return None, False
                    try:
                        vals = [float(eval_py_const(a, env)) for a in node.left.args]
                        if len(vals) == 1 and isinstance(eval_py_const(node.left.args[0], env), list):
                            vals = [float(x) for x in eval_py_const(node.left.args[0], env)]
                    except Exception:
                        # Check keywords X/Y/Z
                        try:
                            kw = {k.arg: float(eval_py_const(k.value, env)) for k in node.left.keywords if k.arg}
                            vals = [kw.get("X", 0.0), kw.get("Y", 0.0), kw.get("Z", 0.0)]
                        except Exception:
                            return None, False
                    while len(vals) < 3:
                        vals.append(0.0)
                    nm = fresh()
                    if node.left.func.id == "Pos":
                        ops.append({"op": "translate", "out": nm, "src": rhs, "dx": vals[0], "dy": vals[1], "dz": vals[2]})
                        return nm, hc
                    else:
                        cur = rhs
                        for ax_i, ang in enumerate(vals[:3]):
                            if abs(ang) > 1e-12:
                                nxt = fresh()
                                ax = [0.0, 0.0, 0.0]
                                ax[ax_i] = 1.0
                                ops.append({"op": "rotate", "out": nxt, "src": cur, "px": 0.0, "py": 0.0, "pz": 0.0, "ax": ax[0], "ay": ax[1], "az": ax[2], "deg": ang})
                                cur = nxt
                        return cur, hc
                return None, False
            if isinstance(node.op, (ast.Add, ast.Sub, ast.BitAnd)):
                a, hc1 = build_expr(node.left, ops, env, shapes, ctr)
                b, hc2 = build_expr(node.right, ops, env, shapes, ctr)
                if a is None or b is None:
                    return None, False
                nm = fresh()
                op_name = {ast.Add: "union", ast.Sub: "diff", ast.BitAnd: "inter"}[type(node.op)]
                ops.append({"op": op_name, "out": nm, "a": a, "b": b})
                return nm, (hc1 or hc2)
            return None, False

        if isinstance(node, ast.Call):
            fn = node.func
            # Box(l, w, h, align=...) or Solid.make_box(l, w, h)
            fname = ""
            if isinstance(fn, ast.Name):
                fname = fn.id
            elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                fname = f"{fn.value.id}.{fn.attr}"
            elif isinstance(fn, ast.Attribute):
                # Method call on a shape: .fuse(), .cut(), .intersect(), .moved(), .translate(), .rotate(), .mirror()
                base, hc1 = build_expr(fn.value, ops, env, shapes, ctr)
                if base is None:
                    return None, False
                if fn.attr in ("fuse", "cut", "intersect") and len(node.args) == 1:
                    other, hc2 = build_expr(node.args[0], ops, env, shapes, ctr)
                    if other is None:
                        return None, False
                    nm = fresh()
                    op_map = {"fuse": "union", "cut": "diff", "intersect": "inter"}
                    ops.append({"op": op_map[fn.attr], "out": nm, "a": base, "b": other})
                    return nm, (hc1 or hc2)
                if fn.attr == "translate" and len(node.args) == 1:
                    try:
                        v = eval_py_const(node.args[0], env)
                        if isinstance(v, list) and len(v) == 3:
                            nm = fresh()
                            ops.append({"op": "translate", "out": nm, "src": base, "dx": float(v[0]), "dy": float(v[1]), "dz": float(v[2])})
                            return nm, hc1
                    except Exception:
                        return None, False
                return None, False

            if fname in ("Box", "Solid.make_box"):
                try:
                    args = [float(eval_py_const(a, env)) for a in node.args]
                    kw = {k.arg: eval_py_const(k.value, env) for k in node.keywords if k.arg}
                    l = args[0] if len(args) > 0 else float(kw.get("length", 0))
                    w = args[1] if len(args) > 1 else float(kw.get("width", 0))
                    h = args[2] if len(args) > 2 else float(kw.get("height", 0))
                    if l <= 0 or w <= 0 or h <= 0 or max(l, w, h) > 10000:
                        return None, False
                    if fname == "Solid.make_box":
                        x, y, z = 0.0, 0.0, 0.0
                    else:
                        al = kw.get("align", ["Align.CENTER", "Align.CENTER", "Align.CENTER"])
                        if isinstance(al, str):
                            al = [al, al, al]
                        if not isinstance(al, list) or len(al) != 3:
                            return None, False
                        x, y, z = _align_offset(l, str(al[0])), _align_offset(w, str(al[1])), _align_offset(h, str(al[2]))
                    nm = fresh()
                    ops.append({"op": "box", "out": nm, "x": x, "y": y, "z": z, "dx": l, "dy": w, "dz": h})
                    return nm, False
                except Exception:
                    return None, False

            if fname in ("Cylinder", "Solid.make_cylinder"):
                try:
                    args = [float(eval_py_const(a, env)) for a in node.args]
                    kw = {k.arg: eval_py_const(k.value, env) for k in node.keywords if k.arg}
                    if "arc_size" in kw and abs(float(kw["arc_size"]) - 360.0) > 1e-6:
                        return None, False
                    if len(args) > 2:
                        return None, False
                    r = args[0] if len(args) > 0 else float(kw.get("radius", 0))
                    h = args[1] if len(args) > 1 else float(kw.get("height", 0))
                    if r <= 0 or h <= 0 or max(r, h) > 5000:
                        return None, False
                    cz = 0.0 if fname == "Solid.make_cylinder" else _align_offset(h, str(kw.get("align", ["Align.CENTER", "Align.CENTER", "Align.CENTER"])[2]) if isinstance(kw.get("align"), list) else "Align.CENTER")
                    nm = fresh()
                    ops.append({"op": "cylinder", "out": nm, "r": r, "h": h, "cz": cz})
                    return nm, True
                except Exception:
                    return None, False

            if fname in ("Sphere", "Solid.make_sphere"):
                try:
                    args = [float(eval_py_const(a, env)) for a in node.args]
                    kw = {k.arg: eval_py_const(k.value, env) for k in node.keywords if k.arg}
                    if len(args) > 1 or any(k in kw for k in ("arc_size1", "arc_size2", "arc_size3")):
                        return None, False
                    r = args[0] if len(args) > 0 else float(kw.get("radius", 0))
                    if r <= 0 or r > 5000:
                        return None, False
                    nm = fresh()
                    ops.append({"op": "sphere", "out": nm, "r": r})
                    return nm, True
                except Exception:
                    return None, False

            if fname in ("Cone", "Solid.make_cone"):
                try:
                    args = [float(eval_py_const(a, env)) for a in node.args]
                    kw = {k.arg: eval_py_const(k.value, env) for k in node.keywords if k.arg}
                    if len(args) > 3 or "arc_size" in kw:
                        return None, False
                    r1 = args[0] if len(args) > 0 else float(kw.get("bottom_radius", 0))
                    r2 = args[1] if len(args) > 1 else float(kw.get("top_radius", 0))
                    h = args[2] if len(args) > 2 else float(kw.get("height", 0))
                    if r1 < 0 or r2 < 0 or (r1 == 0 and r2 == 0) or h <= 0 or max(r1, r2, h) > 5000:
                        return None, False
                    nm = fresh()
                    ops.append({"op": "cone", "out": nm, "r1": r1, "r2": r2, "h": h})
                    return nm, True
                except Exception:
                    return None, False

            if fname in ("Torus", "Solid.make_torus"):
                try:
                    args = [float(eval_py_const(a, env)) for a in node.args]
                    kw = {k.arg: eval_py_const(k.value, env) for k in node.keywords if k.arg}
                    if len(args) > 2 or any(k in kw for k in ("minor_start_angle", "minor_end_angle", "major_angle")):
                        return None, False
                    rmaj = args[0] if len(args) > 0 else float(kw.get("major_radius", 0))
                    rmin = args[1] if len(args) > 1 else float(kw.get("minor_radius", 0))
                    if rmin <= 0 or rmaj <= rmin or rmaj > 5000:
                        return None, False
                    nm = fresh()
                    ops.append({"op": "torus", "out": nm, "rmaj": rmaj, "rmin": rmin})
                    return nm, True
                except Exception:
                    return None, False

        return None, False

    for rdir, _, files in os.walk(root):
        for fn in sorted(files):
            if not fn.endswith(".py"):
                continue
            p = os.path.join(rdir, fn)
            rel = os.path.relpath(p, os.path.join(REPOS, "build123d"))
            txt = open(p, errors="ignore").read()
            try:
                tree = ast.parse(txt)
            except Exception:
                continue
            for node in ast.walk(tree):
                if not isinstance(node, ast.FunctionDef) or not node.name.startswith("test_"):
                    continue
                env: dict[str, Any] = {}
                shapes: dict[str, str] = {}
                shape_curved: dict[str, bool] = {}
                ops: list[dict[str, Any]] = []
                ctr = [0]
                last_sh: str | None = None
                last_hc = False
                for stmt in node.body:
                    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                        tgt = stmt.targets[0].id
                        # Try shape first
                        sh, hc = build_expr(stmt.value, ops, env, shapes, ctr)
                        if sh is not None:
                            shapes[tgt] = sh
                            shape_curved[tgt] = hc
                            last_sh = sh
                            last_hc = hc
                            continue
                        try:
                            env[tgt] = eval_py_const(stmt.value, env)
                        except Exception:
                            pass
                    elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name) and stmt.target.id in shapes:
                        if isinstance(stmt.op, (ast.Add, ast.Sub, ast.BitAnd)):
                            rhs, hc2 = build_expr(stmt.value, ops, env, shapes, ctr)
                            if rhs is not None:
                                ctr[0] += 1
                                nm = f"s{ctr[0]}"
                                op_name = {ast.Add: "union", ast.Sub: "diff", ast.BitAnd: "inter"}[type(stmt.op)]
                                ops.append({"op": op_name, "out": nm, "a": shapes[stmt.target.id], "b": rhs})
                                shapes[stmt.target.id] = nm
                                shape_curved[stmt.target.id] = shape_curved.get(stmt.target.id, False) or hc2
                                last_sh = nm
                                last_hc = shape_curved[stmt.target.id]
                if last_sh is not None and ops:
                    # Only keep tests that either have >= 1 boolean/transform OR a non-trivial solid
                    tid = f"build123d/{rel}::{node.name}"
                    if tid in seen_ids:
                        continue
                    seen_ids.add(tid)
                    # Determine if curved anywhere in ops leading to last_sh
                    is_curved = any(o["op"] in ("cylinder", "sphere", "cone", "torus") for o in ops)
                    out.append({
                        "id": tid,
                        "source_cad": "build123d",
                        "repo": "gumyr/build123d",
                        "commit": sha,
                        "file": rel,
                        "test_name": node.name,
                        "kind": "curved_analytic" if is_curved else "polyhedral",
                        "ops": ops,
                        "result": last_sh,
                        "upstream_expected": {},
                    })
    return out


# ---------------------------------------------------------------------------
# 2. CadQuery Harvester (CadQuery/cadquery)
# ---------------------------------------------------------------------------
def harvest_cadquery() -> list[dict[str, Any]]:
    root = os.path.join(REPOS, "cadquery/tests")
    sha = "5d71e5f8fefd"
    out: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    def parse_cq_chain(node: ast.AST, ops: list[dict[str, Any]], env: dict[str, Any], shapes: dict[str, str], ctr: list[int]) -> str | None:
        # Unroll chained method calls starting at Workplane(...) or a known variable
        chain: list[tuple[str, ast.Call]] = []
        cur = node
        while isinstance(cur, ast.Call) and isinstance(cur.func, ast.Attribute):
            chain.append((cur.func.attr, cur))
            cur = cur.func.value
        chain.reverse()
        plane = "XY"
        cur_sh: str | None = None
        if isinstance(cur, ast.Call) and isinstance(cur.func, ast.Name) and cur.func.id == "Workplane":
            if cur.args:
                try:
                    plane = str(eval_py_const(cur.args[0], env))
                except Exception:
                    return None
            if plane not in ("XY", "XZ", "YZ", "front", "top", "right"):
                return None
        elif isinstance(cur, ast.Name) and cur.id in shapes:
            cur_sh = shapes[cur.id]
        else:
            return None

        pending_rect: tuple[float, float, float, float] | None = None
        pending_circle: tuple[float, float, float] | None = None
        center_xy = [0.0, 0.0]

        def fresh() -> str:
            ctr[0] += 1
            return f"c{ctr[0]}"

        for mname, call in chain:
            try:
                args = [eval_py_const(a, env) for a in call.args] if mname not in ("cut", "union", "intersect") else []
                kw = {k.arg: eval_py_const(k.value, env) for k in call.keywords if k.arg} if mname not in ("cut", "union", "intersect") else {}
            except Exception:
                return None

            if mname == "box":
                if len(args) < 3:
                    return None
                l, w, h = float(args[0]), float(args[1]), float(args[2])
                if l <= 0 or w <= 0 or h <= 0 or max(l, w, h) > 5000:
                    return None
                centered = kw.get("centered", True)
                if isinstance(centered, bool):
                    cx = (-0.5 * l if centered else 0.0) + center_xy[0]
                    cy = (-0.5 * w if centered else 0.0) + center_xy[1]
                    cz = -0.5 * h if centered else 0.0
                elif isinstance(centered, list) and len(centered) == 3:
                    cx = (-0.5 * l if centered[0] else 0.0) + center_xy[0]
                    cy = (-0.5 * w if centered[1] else 0.0) + center_xy[1]
                    cz = -0.5 * h if centered[2] else 0.0
                else:
                    return None
                nm = fresh()
                ops.append({"op": "box", "out": nm, "x": cx, "y": cy, "z": cz, "dx": l, "dy": w, "dz": h})
                if cur_sh is not None and kw.get("combine", True):
                    nm2 = fresh()
                    ops.append({"op": "union", "out": nm2, "a": cur_sh, "b": nm})
                    cur_sh = nm2
                else:
                    cur_sh = nm
            elif mname == "rect":
                if len(args) < 2:
                    return None
                rw, rh = float(args[0]), float(args[1])
                if rw <= 0 or rh <= 0 or max(rw, rh) > 5000:
                    return None
                cent = kw.get("centered", True)
                x0 = center_xy[0] - (0.5 * rw if cent is True or (isinstance(cent, list) and cent[0]) else 0.0)
                y0 = center_xy[1] - (0.5 * rh if cent is True or (isinstance(cent, list) and cent[1]) else 0.0)
                pending_rect = (x0, y0, rw, rh)
                pending_circle = None
            elif mname == "circle":
                if len(args) < 1:
                    return None
                r = float(args[0])
                if r <= 0 or r > 5000:
                    return None
                pending_circle = (center_xy[0], center_xy[1], r)
                pending_rect = None
            elif mname == "center":
                if len(args) >= 2:
                    center_xy[0] += float(args[0])
                    center_xy[1] += float(args[1])
            elif mname == "extrude":
                if len(args) < 1 or not isinstance(args[0], (int, float)):
                    return None
                dist = float(args[0])
                if abs(dist) < 1e-9 or abs(dist) > 5000:
                    return None
                z0, dz = (0.0, dist) if dist > 0 else (dist, -dist)
                if kw.get("both", False):
                    z0, dz = -abs(dist), 2.0 * abs(dist)
                if pending_rect is not None:
                    x0, y0, rw, rh = pending_rect
                    nm = fresh()
                    ops.append({"op": "box", "out": nm, "x": x0, "y": y0, "z": z0, "dx": rw, "dy": rh, "dz": dz})
                    pending_rect = None
                elif pending_circle is not None:
                    cx, cy, r = pending_circle
                    nm = fresh()
                    ops.append({"op": "cylinder", "out": nm, "r": r, "h": dz, "cx": cx, "cy": cy, "cz": z0})
                    pending_circle = None
                else:
                    return None
                if cur_sh is not None and kw.get("combine", True):
                    nm2 = fresh()
                    ops.append({"op": "union", "out": nm2, "a": cur_sh, "b": nm})
                    cur_sh = nm2
                else:
                    cur_sh = nm
            elif mname == "translate":
                if cur_sh is None or len(args) != 1 or not isinstance(args[0], list) or len(args[0]) != 3:
                    return None
                nm = fresh()
                ops.append({"op": "translate", "out": nm, "src": cur_sh, "dx": float(args[0][0]), "dy": float(args[0][1]), "dz": float(args[0][2])})
                cur_sh = nm
            elif mname == "rotate":
                if cur_sh is None or len(args) != 3:
                    return None
                p1, p2, deg = args[0], args[1], float(args[2])
                if not (isinstance(p1, list) and isinstance(p2, list) and len(p1) == 3 and len(p2) == 3):
                    return None
                ax = [float(p2[i]) - float(p1[i]) for i in range(3)]
                if math.sqrt(sum(v * v for v in ax)) < 1e-12:
                    return None
                nm = fresh()
                ops.append({"op": "rotate", "out": nm, "src": cur_sh, "px": float(p1[0]), "py": float(p1[1]), "pz": float(p1[2]), "ax": ax[0], "ay": ax[1], "az": ax[2], "deg": deg})
                cur_sh = nm
            elif mname in ("cut", "union", "intersect"):
                if cur_sh is None or len(call.args) != 1:
                    return None
                other = parse_cq_chain(call.args[0], ops, env, shapes, ctr)
                if other is None:
                    return None
                nm = fresh()
                op_map = {"cut": "diff", "union": "union", "intersect": "inter"}
                ops.append({"op": op_map[mname], "out": nm, "a": cur_sh, "b": other})
                cur_sh = nm
            elif mname in ("val", "findSolid", "clean"):
                continue
            else:
                return None
        return cur_sh

    for rdir, _, files in os.walk(root):
        for fn in sorted(files):
            if not fn.endswith(".py"):
                continue
            p = os.path.join(rdir, fn)
            rel = os.path.relpath(p, os.path.join(REPOS, "cadquery"))
            txt = open(p, errors="ignore").read()
            try:
                tree = ast.parse(txt)
            except Exception:
                continue
            for node in ast.walk(tree):
                if not isinstance(node, ast.FunctionDef) or not node.name.startswith("test"):
                    continue
                env: dict[str, Any] = {}
                shapes: dict[str, str] = {}
                ops: list[dict[str, Any]] = []
                ctr = [0]
                last_sh: str | None = None
                for stmt in node.body:
                    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                        tgt = stmt.targets[0].id
                        sh = parse_cq_chain(stmt.value, ops, env, shapes, ctr)
                        if sh is not None:
                            shapes[tgt] = sh
                            last_sh = sh
                            continue
                        try:
                            env[tgt] = eval_py_const(stmt.value, env)
                        except Exception:
                            pass
                if last_sh is not None and ops:
                    tid = f"cadquery/{rel}::{node.name}"
                    if tid in seen_ids:
                        continue
                    seen_ids.add(tid)
                    is_curved = any(o["op"] in ("cylinder", "sphere", "cone", "torus") for o in ops)
                    out.append({
                        "id": tid,
                        "source_cad": "CadQuery",
                        "repo": "CadQuery/cadquery",
                        "commit": sha,
                        "file": rel,
                        "test_name": node.name,
                        "kind": "curved_analytic" if is_curved else "polyhedral",
                        "ops": ops,
                        "result": last_sh,
                        "upstream_expected": {},
                    })
    return out


# ---------------------------------------------------------------------------
# 3. FreeCAD 1.1.3 Harvester (/usr/lib/freecad/Mod/{Part,PartDesign})
# ---------------------------------------------------------------------------
def harvest_freecad() -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    fc_ver = "FreeCAD-1.1.3-20260725"

    def parse_fc_expr(node: ast.AST, ops: list[dict[str, Any]], env: dict[str, Any], shapes: dict[str, str], ctr: list[int]) -> str | None:
        def fresh() -> str:
            ctr[0] += 1
            return f"f{ctr[0]}"

        if isinstance(node, ast.Name) and node.id in shapes:
            return shapes[node.id]
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            attr = node.func.attr
            # Part.makeBox / makeCylinder / makeSphere / makeCone / makeTorus
            if isinstance(node.func.value, ast.Name) and node.func.value.id == "Part":
                try:
                    args = [eval_py_const(a, env) for a in node.args]
                except Exception:
                    return None
                if attr == "makeBox" and len(args) in (3, 4):
                    l, w, h = float(args[0]), float(args[1]), float(args[2])
                    if l <= 0 or w <= 0 or h <= 0 or max(l, w, h) > 5000:
                        return None
                    x, y, z = (float(args[3][0]), float(args[3][1]), float(args[3][2])) if len(args) == 4 and isinstance(args[3], list) else (0.0, 0.0, 0.0)
                    nm = fresh()
                    ops.append({"op": "box", "out": nm, "x": x, "y": y, "z": z, "dx": l, "dy": w, "dz": h})
                    return nm
                if attr == "makeCylinder" and len(args) in (2, 3):
                    r, h = float(args[0]), float(args[1])
                    if r <= 0 or h <= 0 or max(r, h) > 5000:
                        return None
                    cx, cy, cz = (float(args[2][0]), float(args[2][1]), float(args[2][2])) if len(args) == 3 and isinstance(args[2], list) else (0.0, 0.0, 0.0)
                    nm = fresh()
                    ops.append({"op": "cylinder", "out": nm, "r": r, "h": h, "cx": cx, "cy": cy, "cz": cz})
                    return nm
                if attr == "makeSphere" and len(args) in (1, 2):
                    r = float(args[0])
                    if r <= 0 or r > 5000:
                        return None
                    cx, cy, cz = (float(args[1][0]), float(args[1][1]), float(args[1][2])) if len(args) == 2 and isinstance(args[1], list) else (0.0, 0.0, 0.0)
                    nm = fresh()
                    ops.append({"op": "sphere", "out": nm, "r": r, "cx": cx, "cy": cy, "cz": cz})
                    return nm
                if attr == "makeCone" and len(args) in (3, 4):
                    r1, r2, h = float(args[0]), float(args[1]), float(args[2])
                    if r1 < 0 or r2 < 0 or (r1 == 0 and r2 == 0) or h <= 0 or max(r1, r2, h) > 5000:
                        return None
                    cx, cy, cz = (float(args[3][0]), float(args[3][1]), float(args[3][2])) if len(args) == 4 and isinstance(args[3], list) else (0.0, 0.0, 0.0)
                    nm = fresh()
                    ops.append({"op": "cone", "out": nm, "r1": r1, "r2": r2, "h": h, "cx": cx, "cy": cy, "cz": cz})
                    return nm
                if attr == "makeTorus" and len(args) in (2, 3):
                    rmaj, rmin = float(args[0]), float(args[1])
                    if rmin <= 0 or rmaj <= rmin or rmaj > 5000:
                        return None
                    cx, cy, cz = (float(args[2][0]), float(args[2][1]), float(args[2][2])) if len(args) == 3 and isinstance(args[2], list) else (0.0, 0.0, 0.0)
                    nm = fresh()
                    ops.append({"op": "torus", "out": nm, "rmaj": rmaj, "rmin": rmin, "cx": cx, "cy": cy, "cz": cz})
                    return nm
                return None

            base = parse_fc_expr(node.func.value, ops, env, shapes, ctr)
            if base is not None:
                if attr in ("fuse", "cut", "common") and len(node.args) == 1:
                    other = parse_fc_expr(node.args[0], ops, env, shapes, ctr)
                    if other is not None:
                        nm = fresh()
                        op_map = {"fuse": "union", "cut": "diff", "common": "inter"}
                        ops.append({"op": op_map[attr], "out": nm, "a": base, "b": other})
                        return nm
                if attr == "translated" and len(node.args) == 1:
                    try:
                        v = eval_py_const(node.args[0], env)
                        if isinstance(v, list) and len(v) == 3:
                            nm = fresh()
                            ops.append({"op": "translate", "out": nm, "src": base, "dx": float(v[0]), "dy": float(v[1]), "dz": float(v[2])})
                            return nm
                    except Exception:
                        pass
                if attr == "rotated" and len(node.args) == 3:
                    try:
                        p, ax, deg = eval_py_const(node.args[0], env), eval_py_const(node.args[1], env), float(eval_py_const(node.args[2], env))
                        if isinstance(p, list) and isinstance(ax, list):
                            nm = fresh()
                            ops.append({"op": "rotate", "out": nm, "src": base, "px": float(p[0]), "py": float(p[1]), "pz": float(p[2]), "ax": float(ax[0]), "ay": float(ax[1]), "az": float(ax[2]), "deg": deg})
                            return nm
                    except Exception:
                        pass
        return None

    for root_d in ["/usr/lib/freecad/Mod/Part", "/usr/lib/freecad/Mod/PartDesign"]:
        for rdir, _, files in os.walk(root_d):
            for fn in sorted(files):
                if not fn.endswith(".py"):
                    continue
                p = os.path.join(rdir, fn)
                rel = os.path.relpath(p, "/usr/lib/freecad")
                txt = open(p, errors="ignore").read()
                try:
                    tree = ast.parse(txt)
                except Exception:
                    continue
                for node in ast.walk(tree):
                    if not isinstance(node, ast.FunctionDef) or not node.name.startswith("test"):
                        continue
                    env: dict[str, Any] = {}
                    shapes: dict[str, str] = {}
                    ops: list[dict[str, Any]] = []
                    ctr = [0]
                    last_sh: str | None = None
                    for stmt in node.body:
                        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                            tgt = stmt.targets[0].id
                            sh = parse_fc_expr(stmt.value, ops, env, shapes, ctr)
                            if sh is not None:
                                shapes[tgt] = sh
                                last_sh = sh
                                continue
                            try:
                                env[tgt] = eval_py_const(stmt.value, env)
                            except Exception:
                                pass
                        elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Attribute):
                            # Handle in-place box.translate(Vector(...)) / box.rotate(...)
                            if isinstance(stmt.value.func.value, ast.Name) and stmt.value.func.value.id in shapes:
                                nm_v = stmt.value.func.value.id
                                if stmt.value.func.attr == "translate" and len(stmt.value.args) == 1:
                                    try:
                                        v = eval_py_const(stmt.value.args[0], env)
                                        if isinstance(v, list) and len(v) == 3:
                                            ctr[0] += 1
                                            nxt = f"f{ctr[0]}"
                                            ops.append({"op": "translate", "out": nxt, "src": shapes[nm_v], "dx": float(v[0]), "dy": float(v[1]), "dz": float(v[2])})
                                            shapes[nm_v] = nxt
                                            last_sh = nxt
                                    except Exception:
                                        pass
                                elif stmt.value.func.attr == "rotate" and len(stmt.value.args) == 3:
                                    try:
                                        pt, ax, deg = eval_py_const(stmt.value.args[0], env), eval_py_const(stmt.value.args[1], env), float(eval_py_const(stmt.value.args[2], env))
                                        if isinstance(pt, list) and isinstance(ax, list):
                                            ctr[0] += 1
                                            nxt = f"f{ctr[0]}"
                                            ops.append({"op": "rotate", "out": nxt, "src": shapes[nm_v], "px": float(pt[0]), "py": float(pt[1]), "pz": float(pt[2]), "ax": float(ax[0]), "ay": float(ax[1]), "az": float(ax[2]), "deg": deg})
                                            shapes[nm_v] = nxt
                                            last_sh = nxt
                                    except Exception:
                                        pass
                    if last_sh is not None and ops:
                        tid = f"freecad/{rel}::{node.name}"
                        if tid in seen_ids:
                            continue
                        seen_ids.add(tid)
                        is_curved = any(o["op"] in ("cylinder", "sphere", "cone", "torus") for o in ops)
                        out.append({
                            "id": tid,
                            "source_cad": "FreeCAD",
                            "repo": "FreeCAD/FreeCAD",
                            "commit": fc_ver,
                            "file": rel,
                            "test_name": node.name,
                            "kind": "curved_analytic" if is_curved else "polyhedral",
                            "ops": ops,
                            "result": last_sh,
                            "upstream_expected": {},
                        })
    return out


# ---------------------------------------------------------------------------
# 4. Truck ShapeOps Harvester (ricosjp/truck)
# ---------------------------------------------------------------------------
def harvest_truck() -> list[dict[str, Any]]:
    p = os.path.join(REPOS, "truck/truck-shapeops/src/transversal/integrate/tests.rs")
    sha = "bb625a734768"
    if not os.path.exists(p):
        return []
    txt = open(p).read()
    out: list[dict[str, Any]] = []

    # Parse exact #[test] functions in truck-shapeops/src/transversal/integrate/tests.rs
    for m in re.finditer(r'#\[test\]\s*fn\s+(\w+)\s*\(\)\s*\{(.*?)\n\}', txt, re.S):
        fname, body = m.group(1), m.group(2)
        cubes: dict[str, tuple[float, float, float, float]] = {}
        for cm in re.finditer(r'let\s+(?:mut\s+)?(\w+)\s*=\s*cube\(\s*Point3::(origin\(\)|new\(([^)]+)\))\s*,\s*([0-9.eE+-]+)\s*\)', body):
            vname = cm.group(1)
            if cm.group(2) == "origin()":
                ox, oy, oz = 0.0, 0.0, 0.0
            else:
                try:
                    ox, oy, oz = [float(x.strip()) for x in cm.group(3).split(",")]
                except ValueError:
                    continue
            sz = float(cm.group(4))
            cubes[vname] = (ox, oy, oz, sz)
        if len(cubes) < 2:
            continue
        # Find crate::or(a, b, ...) and crate::and(a, b, ...) calls
        bool_ops = []
        if "crate::or(" in body:
            bool_ops.append(("union", "or"))
        if "crate::and(" in body:
            bool_ops.append(("inter", "and"))
        # Check if `not()` (negated inner cube = difference) is used!
        has_not = ".not()" in body
        names = list(cubes.keys())
        # Build exact pairs
        if has_not and len(names) == 2:
            # In Truck, a.and(b.not()) = diff(a, b)
            a_nm, b_nm = names[0], names[1]
            ops = [
                {"op": "box", "out": "a", "x": cubes[a_nm][0], "y": cubes[a_nm][1], "z": cubes[a_nm][2], "dx": cubes[a_nm][3], "dy": cubes[a_nm][3], "dz": cubes[a_nm][3]},
                {"op": "box", "out": "b", "x": cubes[b_nm][0], "y": cubes[b_nm][1], "z": cubes[b_nm][2], "dx": cubes[b_nm][3], "dy": cubes[b_nm][3], "dz": cubes[b_nm][3]},
                {"op": "diff", "out": "res", "a": "a", "b": "b"},
            ]
            out.append({
                "id": f"truck/shapeops/{fname}::diff",
                "source_cad": "Truck",
                "repo": "ricosjp/truck",
                "commit": sha,
                "file": "truck-shapeops/src/transversal/integrate/tests.rs",
                "test_name": fname,
                "kind": "polyhedral",
                "ops": ops,
                "result": "res",
                "upstream_expected": {},
            })
        elif not has_not and len(names) == 2:
            a_nm, b_nm = names[0], names[1]
            for op_kind, tag in bool_ops:
                ops = [
                    {"op": "box", "out": "a", "x": cubes[a_nm][0], "y": cubes[a_nm][1], "z": cubes[a_nm][2], "dx": cubes[a_nm][3], "dy": cubes[a_nm][3], "dz": cubes[a_nm][3]},
                    {"op": "box", "out": "b", "x": cubes[b_nm][0], "y": cubes[b_nm][1], "z": cubes[b_nm][2], "dx": cubes[b_nm][3], "dy": cubes[b_nm][3], "dz": cubes[b_nm][3]},
                    {"op": op_kind, "out": "res", "a": "a", "b": "b"},
                ]
                out.append({
                    "id": f"truck/shapeops/{fname}::{tag}",
                    "source_cad": "Truck",
                    "repo": "ricosjp/truck",
                    "commit": sha,
                    "file": "truck-shapeops/src/transversal/integrate/tests.rs",
                    "test_name": fname,
                    "kind": "polyhedral",
                    "ops": ops,
                    "result": "res",
                    "upstream_expected": {},
                })
        elif len(names) == 3 and has_not:
            # hollow_cube_and_island / cut_through_cavity: (outer - hole) + island or similar
            n0, n1, n2 = names[0], names[1], names[2]
            ops = [
                {"op": "box", "out": "a", "x": cubes[n0][0], "y": cubes[n0][1], "z": cubes[n0][2], "dx": cubes[n0][3], "dy": cubes[n0][3], "dz": cubes[n0][3]},
                {"op": "box", "out": "b", "x": cubes[n1][0], "y": cubes[n1][1], "z": cubes[n1][2], "dx": cubes[n1][3], "dy": cubes[n1][3], "dz": cubes[n1][3]},
                {"op": "box", "out": "c", "x": cubes[n2][0], "y": cubes[n2][1], "z": cubes[n2][2], "dx": cubes[n2][3], "dy": cubes[n2][3], "dz": cubes[n2][3]},
                {"op": "diff", "out": "ab", "a": "a", "b": "b"},
                {"op": "diff" if "cut_through" in fname else "union", "out": "res", "a": "ab", "b": "c"},
            ]
            out.append({
                "id": f"truck/shapeops/{fname}",
                "source_cad": "Truck",
                "repo": "ricosjp/truck",
                "commit": sha,
                "file": "truck-shapeops/src/transversal/integrate/tests.rs",
                "test_name": fname,
                "kind": "polyhedral",
                "ops": ops,
                "result": "res",
                "upstream_expected": {},
            })
    return out


# ---------------------------------------------------------------------------
# 5. Manifold Harvester (elalish/manifold)
# ---------------------------------------------------------------------------
def harvest_manifold() -> list[dict[str, Any]]:
    sha = "48cd5251f7b7"
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for fn in ["test/boolean_test.cpp", "test/manifold_test.cpp", "test/properties_test.cpp"]:
        p = os.path.join(REPOS, "manifold", fn)
        if not os.path.exists(p):
            continue
        txt = open(p, errors="ignore").read()
        for m in re.finditer(r'TEST\(([^,]+),\s*([^)]+)\)\s*\{(.*?)\n\}', txt, re.S):
            suite, name, body = m.group(1).strip(), m.group(2).strip(), m.group(3)
            # Parse simple Cube chains: Manifold var = Manifold::Cube(...) [.Translate(...)] [.Rotate(...)] [.Scale(...)]
            vars_map: dict[str, str] = {}
            ops: list[dict[str, Any]] = []
            ctr = [0]

            def fresh() -> str:
                ctr[0] += 1
                return f"m{ctr[0]}"

            def parse_cube_expr(expr: str) -> str | None:
                e = expr.strip()
                # Check simple binary a + b, a - b, a ^ b on known vars
                bm = re.fullmatch(r'(\w+)\s*([+\-^])\s*(\w+)', e)
                if bm and bm.group(1) in vars_map and bm.group(3) in vars_map:
                    nm = fresh()
                    op_map = {"+": "union", "-": "diff", "^": "inter"}
                    ops.append({"op": op_map[bm.group(2)], "out": nm, "a": vars_map[bm.group(1)], "b": vars_map[bm.group(3)]})
                    return nm
                # Check var + var.Translate({x,y,z})
                bm2 = re.fullmatch(r'(\w+)\s*([+\-^])\s*(\w+)\.Translate\(\{([^}]+)\}\)', e)
                if bm2 and bm2.group(1) in vars_map and bm2.group(3) in vars_map:
                    try:
                        dx, dy, dz = [float(x.strip()) for x in bm2.group(4).split(",")]
                    except Exception:
                        return None
                    t_nm = fresh()
                    ops.append({"op": "translate", "out": t_nm, "src": vars_map[bm2.group(3)], "dx": dx, "dy": dy, "dz": dz})
                    nm = fresh()
                    op_map = {"+": "union", "-": "diff", "^": "inter"}
                    ops.append({"op": op_map[bm2.group(2)], "out": nm, "a": vars_map[bm2.group(1)], "b": t_nm})
                    return nm
                # Check Manifold::Cube(...)
                cm = re.match(r'Manifold::Cube\(([^)]*)\)(.*)', e)
                if cm:
                    arg_s = cm.group(1).strip()
                    rest = cm.group(2).strip()
                    dx, dy, dz = 1.0, 1.0, 1.0
                    center = False
                    if arg_s:
                        # Handle vec3(s), vec3(x,y,z), {x,y,z}, optional ", true/false"
                        if "true" in arg_s:
                            center = True
                        vm = re.search(r'(?:vec3\(|[\{])([^)\}]*)[)\}]', arg_s)
                        if vm:
                            try:
                                nums = [float(x.strip().rstrip("f")) for x in vm.group(1).split(",") if x.strip()]
                                if len(nums) == 1:
                                    dx = dy = dz = nums[0]
                                elif len(nums) == 3:
                                    dx, dy, dz = nums
                                else:
                                    return None
                            except Exception:
                                return None
                        elif arg_s not in ("", "true", "false"):
                            return None
                    if dx <= 0 or dy <= 0 or dz <= 0 or max(dx, dy, dz) > 5000:
                        return None
                    x = -0.5 * dx if center else 0.0
                    y = -0.5 * dy if center else 0.0
                    z = -0.5 * dz if center else 0.0
                    cur = fresh()
                    ops.append({"op": "box", "out": cur, "x": x, "y": y, "z": z, "dx": dx, "dy": dy, "dz": dz})
                    # Parse trailing .Translate / .Rotate / .Scale / .AsOriginal / .CalculateNormals
                    for tm in re.finditer(r'\.(Translate|Rotate|Scale|AsOriginal|CalculateNormals)\(([^)]*)\)', rest):
                        mname, margs = tm.group(1), tm.group(2).strip()
                        if mname in ("AsOriginal", "CalculateNormals"):
                            continue
                        nums_m = re.findall(r'[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?', margs)
                        try:
                            nums = [float(x) for x in nums_m]
                        except Exception:
                            return None
                        if mname == "Translate" and len(nums) == 3:
                            nxt = fresh()
                            ops.append({"op": "translate", "out": nxt, "src": cur, "dx": nums[0], "dy": nums[1], "dz": nums[2]})
                            cur = nxt
                        elif mname == "Rotate" and 1 <= len(nums) <= 3:
                            while len(nums) < 3:
                                nums.append(0.0)
                            for ax_i, ang in enumerate(nums):
                                if abs(ang) > 1e-12:
                                    nxt = fresh()
                                    ax = [0.0, 0.0, 0.0]
                                    ax[ax_i] = 1.0
                                    ops.append({"op": "rotate", "out": nxt, "src": cur, "px": 0.0, "py": 0.0, "pz": 0.0, "ax": ax[0], "ay": ax[1], "az": ax[2], "deg": ang})
                                    cur = nxt
                        elif mname == "Scale" and len(nums) in (1, 3):
                            sx, sy, sz = (nums[0], nums[0], nums[0]) if len(nums) == 1 else (nums[0], nums[1], nums[2])
                            # Check for exact mirror (-1) or positive box resize
                            if sx < 0 or sy < 0 or sz < 0:
                                # Apply positive scale then mirror
                                if abs(sx) != 1.0 or abs(sy) != 1.0 or abs(sz) != 1.0:
                                    nxt = fresh()
                                    ops.append({"op": "scale", "out": nxt, "src": cur, "sx": abs(sx), "sy": abs(sy), "sz": abs(sz)})
                                    cur = nxt
                                for ax_i, sv in enumerate((sx, sy, sz)):
                                    if sv < 0:
                                        nxt = fresh()
                                        n = [0.0, 0.0, 0.0]
                                        n[ax_i] = 1.0
                                        ops.append({"op": "mirror", "out": nxt, "src": cur, "px": 0.0, "py": 0.0, "pz": 0.0, "nx": n[0], "ny": n[1], "nz": n[2]})
                                        cur = nxt
                            else:
                                nxt = fresh()
                                ops.append({"op": "scale", "out": nxt, "src": cur, "sx": sx, "sy": sy, "sz": sz})
                                cur = nxt
                        else:
                            return None
                    return cur
                return None

            last_sh = None
            for line in body.splitlines():
                ls = line.strip().rstrip(";")
                dm = re.match(r'(?:const\s+)?Manifold\s+(\w+)\s*=\s*(.+)', ls)
                if dm:
                    sh = parse_cube_expr(dm.group(2))
                    if sh is not None:
                        vars_map[dm.group(1)] = sh
                        last_sh = sh
            if last_sh is not None and ops and any(o["op"] in ("union", "diff", "inter", "rotate", "mirror") for o in ops):
                tid = f"manifold/{fn}::{suite}.{name}"
                if tid in seen:
                    continue
                seen.add(tid)
                # Extract upstream EXPECT_FLOAT_EQ(result.Volume(), ...) if present
                exp_v = None
                vm = re.search(r'EXPECT_(?:FLOAT|NEAR)_EQ\(\s*\w+\.Volume\(\)\s*,\s*([0-9.eE+-]+)', body)
                if vm:
                    exp_v = float(vm.group(1))
                out.append({
                    "id": tid,
                    "source_cad": "Manifold",
                    "repo": "elalish/manifold",
                    "commit": sha,
                    "file": fn,
                    "test_name": f"{suite}.{name}",
                    "kind": "polyhedral",
                    "ops": ops,
                    "result": last_sh,
                    "upstream_expected": {"volume": exp_v},
                })
    return out


# ---------------------------------------------------------------------------
# 6. OpenSCAD Harvester (openscad/openscad)
# ---------------------------------------------------------------------------
def harvest_openscad() -> list[dict[str, Any]]:
    sha = "b668247d849a"
    scad_root = os.path.join(REPOS, "openscad/tests/data/scad/3D")
    out: list[dict[str, Any]] = []

    def tok_scad(s: str) -> list[str]:
        s = re.sub(r'//.*', '', s)
        s = re.sub(r'/\*.*?\*/', '', s, flags=re.S)
        return re.findall(r'[A-Za-z_]\w*|[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?|[{}()\[\],;=]', s)

    def parse_scad_file(txt: str) -> tuple[list[dict[str, Any]], str | None, bool]:
        if re.search(r'\b(import|surface|text|include|use|hull|minkowski|resize|multmatrix|polyhedron|rotate_extrude|module|function|for|if|let)\b', txt):
            return [], None, False
        toks = tok_scad(txt)
        pos = [0]
        ops: list[dict[str, Any]] = []
        ctr = [0]
        curved = [False]

        def fresh() -> str:
            ctr[0] += 1
            return f"sc{ctr[0]}"

        def peek() -> str | None:
            return toks[pos[0]] if pos[0] < len(toks) else None

        def eat(exp: str | None = None) -> str:
            t = toks[pos[0]]
            if exp is not None and t != exp:
                raise ValueError(f"expected {exp} got {t}")
            pos[0] += 1
            return t

        def parse_val() -> Any:
            t = peek()
            if t == "[":
                eat("[")
                arr = []
                while peek() != "]":
                    arr.append(parse_val())
                    if peek() == ",":
                        eat(",")
                eat("]")
                return arr
            if t in ("true", "false"):
                eat()
                return t == "true"
            if t is not None and re.fullmatch(r'[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?', t):
                eat()
                return float(t)
            raise ValueError(f"val:{t}")

        def parse_args() -> tuple[list[Any], dict[str, Any]]:
            eat("(")
            pargs: list[Any] = []
            kargs: dict[str, Any] = {}
            while peek() != ")":
                if pos[0] + 1 < len(toks) and toks[pos[0] + 1] == "=":
                    k = eat()
                    eat("=")
                    kargs[k] = parse_val()
                else:
                    pargs.append(parse_val())
                if peek() == ",":
                    eat(",")
            eat(")")
            return pargs, kargs

        def parse_stmt() -> str | None:
            if peek() == ";":
                eat(";")
                return None
            if peek() == "{":
                eat("{")
                kids = []
                while peek() != "}":
                    k = parse_stmt()
                    if k is not None:
                        kids.append(k)
                eat("}")
                if not kids:
                    return None
                cur = kids[0]
                for k in kids[1:]:
                    nm = fresh()
                    ops.append({"op": "union", "out": nm, "a": cur, "b": k})
                    cur = nm
                return cur
            cmd = eat()
            pargs, kargs = parse_args()
            if cmd == "cube":
                eat(";")
                sz = pargs[0] if pargs else kargs.get("size", 1.0)
                if isinstance(sz, (int, float)):
                    dx = dy = dz = float(sz)
                elif isinstance(sz, list) and len(sz) == 3:
                    dx, dy, dz = float(sz[0]), float(sz[1]), float(sz[2])
                else:
                    raise ValueError("cube")
                if dx <= 0 or dy <= 0 or dz <= 0 or max(dx, dy, dz) > 5000:
                    return None
                center = bool(pargs[1]) if len(pargs) >= 2 else bool(kargs.get("center", False))
                x, y, z = (-0.5 * dx, -0.5 * dy, -0.5 * dz) if center else (0.0, 0.0, 0.0)
                nm = fresh()
                ops.append({"op": "box", "out": nm, "x": x, "y": y, "z": z, "dx": dx, "dy": dy, "dz": dz})
                return nm
            if cmd == "cylinder":
                eat(";")
                h = float(kargs.get("h", pargs[0] if pargs else 1.0))
                r = float(kargs.get("r", kargs.get("d", 2.0) / 2.0 if "d" in kargs else 1.0))
                r1 = float(kargs.get("r1", kargs.get("d1", 2.0 * r) / 2.0 if "d1" in kargs else r))
                r2 = float(kargs.get("r2", kargs.get("d2", 2.0 * r) / 2.0 if "d2" in kargs else r))
                if h <= 0 or max(r1, r2, h) > 5000 or (r1 <= 0 and r2 <= 0):
                    return None
                center = bool(kargs.get("center", False))
                cz = -0.5 * h if center else 0.0
                curved[0] = True
                nm = fresh()
                if abs(r1 - r2) < 1e-9:
                    ops.append({"op": "cylinder", "out": nm, "r": r1, "h": h, "cz": cz})
                else:
                    ops.append({"op": "cone", "out": nm, "r1": r1, "r2": r2, "h": h, "cz": cz})
                return nm
            if cmd == "sphere":
                eat(";")
                r = float(kargs.get("r", pargs[0] if pargs else (kargs.get("d", 2.0) / 2.0)))
                if r <= 0 or r > 5000:
                    return None
                curved[0] = True
                nm = fresh()
                ops.append({"op": "sphere", "out": nm, "r": r})
                return nm
            if cmd in ("translate", "rotate", "mirror", "scale"):
                child = parse_stmt()
                if child is None:
                    return None
                v = pargs[0] if pargs else kargs.get("v", kargs.get("a"))
                if cmd == "translate" and isinstance(v, list) and len(v) >= 2:
                    dx, dy, dz = float(v[0]), float(v[1]), float(v[2]) if len(v) > 2 else 0.0
                    nm = fresh()
                    ops.append({"op": "translate", "out": nm, "src": child, "dx": dx, "dy": dy, "dz": dz})
                    return nm
                if cmd == "rotate":
                    if isinstance(v, (int, float)):
                        ang = float(v)
                        ax = pargs[1] if len(pargs) >= 2 else [0.0, 0.0, 1.0]
                        nm = fresh()
                        ops.append({"op": "rotate", "out": nm, "src": child, "px": 0.0, "py": 0.0, "pz": 0.0, "ax": float(ax[0]), "ay": float(ax[1]), "az": float(ax[2]), "deg": ang})
                        return nm
                    if isinstance(v, list) and len(v) == 3:
                        cur = child
                        for ax_i, ang in enumerate(v):
                            if abs(float(ang)) > 1e-12:
                                nxt = fresh()
                                ax = [0.0, 0.0, 0.0]
                                ax[ax_i] = 1.0
                                ops.append({"op": "rotate", "out": nxt, "src": cur, "px": 0.0, "py": 0.0, "pz": 0.0, "ax": ax[0], "ay": ax[1], "az": ax[2], "deg": float(ang)})
                                cur = nxt
                        return cur
                if cmd == "mirror" and isinstance(v, list) and len(v) == 3:
                    nm = fresh()
                    ops.append({"op": "mirror", "out": nm, "src": child, "px": 0.0, "py": 0.0, "pz": 0.0, "nx": float(v[0]), "ny": float(v[1]), "nz": float(v[2])})
                    return nm
                if cmd == "scale":
                    if isinstance(v, (int, float)):
                        sx = sy = sz = float(v)
                    elif isinstance(v, list) and len(v) == 3:
                        sx, sy, sz = float(v[0]), float(v[1]), float(v[2])
                    else:
                        raise ValueError("scale")
                    nm = fresh()
                    ops.append({"op": "scale", "out": nm, "src": child, "sx": sx, "sy": sy, "sz": sz})
                    return nm
                raise ValueError(f"xform:{cmd}")
            if cmd in ("union", "difference", "intersection"):
                if peek() == ";":
                    eat(";")
                    return None
                kids: list[str] = []
                if peek() == "{":
                    eat("{")
                    while peek() != "}":
                        k = parse_stmt()
                        if k is not None:
                            kids.append(k)
                    eat("}")
                else:
                    k = parse_stmt()
                    if k is not None:
                        kids.append(k)
                if not kids:
                    return None
                cur = kids[0]
                op_map = {"union": "union", "difference": "diff", "intersection": "inter"}
                for k in kids[1:]:
                    nm = fresh()
                    ops.append({"op": op_map[cmd], "out": nm, "a": cur, "b": k})
                    cur = nm
                return cur
            if cmd == "color":
                return parse_stmt()
            raise ValueError(f"scad_cmd:{cmd}")

        # Parse top-level statements individually as sub-tests if multiple independent top-level solids exist!
        top_results: list[tuple[list[dict[str, Any]], str, bool]] = []
        try:
            while pos[0] < len(toks):
                start_ops = len(ops)
                curved[0] = False
                r = parse_stmt()
                if r is not None:
                    sub_ops = ops[start_ops:]
                    is_c = any(o["op"] in ("cylinder", "sphere", "cone", "torus") for o in sub_ops)
                    top_results.append((sub_ops, r, is_c))
        except Exception:
            pass
        if not top_results:
            return [], None, False
        # Return combined or first? Let caller split per top-level statement!
        return top_results, "MULTI", False

    for rdir, _, files in os.walk(scad_root):
        for fn in sorted(files):
            if not fn.endswith(".scad"):
                continue
            p = os.path.join(rdir, fn)
            rel = os.path.relpath(p, os.path.join(REPOS, "openscad"))
            txt = open(p, errors="ignore").read()
            res, tag, _ = parse_scad_file(txt)
            if tag == "MULTI" and isinstance(res, list):
                for idx, (sub_ops, rname, is_c) in enumerate(res):
                    if not sub_ops:
                        continue
                    out.append({
                        "id": f"openscad/{rel}::stmt{idx}",
                        "source_cad": "OpenSCAD",
                        "repo": "openscad/openscad",
                        "commit": sha,
                        "file": rel,
                        "test_name": f"stmt{idx}",
                        "kind": "curved_analytic" if is_c else "polyhedral",
                        "ops": sub_ops,
                        "result": rname,
                        "upstream_expected": {},
                    })
    return out


# ---------------------------------------------------------------------------
# 7. JSCAD Harvester (jscad/OpenJSCAD.org)
# ---------------------------------------------------------------------------
def harvest_jscad() -> list[dict[str, Any]]:
    sha = "9aa6109a6c15"
    root = os.path.join(REPOS, "jscad/packages/modeling/src")
    out: list[dict[str, Any]] = []
    # Parse concrete cuboid / cube / cylinder / sphere / torus primitive & boolean tests
    for rel in [
        "primitives/cube.test.js",
        "primitives/cuboid.test.js",
        "primitives/cylinder.test.js",
        "primitives/sphere.test.js",
        "primitives/torus.test.js",
        "operations/booleans/unionGeom3.test.js",
        "operations/booleans/subtractGeom3.test.js",
        "operations/booleans/intersectGeom3.test.js",
    ]:
        p = os.path.join(root, rel)
        if not os.path.exists(p):
            continue
        txt = open(p, errors="ignore").read()
        # Extract cuboid({ size: [dx, dy, dz], center: [cx, cy, cz] }) and cube({ size: s, center: [...] })
        idx = 0
        for m in re.finditer(r'(cuboid|cube)\(\s*\{([^}]*)\}\s*\)', txt):
            fn, body = m.group(1), m.group(2)
            sm = re.search(r'size\s*:\s*(\[[^\]]+\]|[0-9.eE+-]+)', body)
            cm = re.search(r'center\s*:\s*\[([^\]]+)\]', body)
            if sm:
                sv = sm.group(1)
                if sv.startswith("["):
                    dx, dy, dz = [float(x.strip()) for x in sv[1:-1].split(",")]
                else:
                    dx = dy = dz = float(sv)
            else:
                dx = dy = dz = 2.0
            cx, cy, cz = [float(x.strip()) for x in cm.group(1).split(",")] if cm else [0.0, 0.0, 0.0]
            if dx > 0 and dy > 0 and dz > 0:
                out.append({
                    "id": f"jscad/{rel}::{fn}_{idx}",
                    "source_cad": "JSCAD",
                    "repo": "jscad/OpenJSCAD.org",
                    "commit": sha,
                    "file": f"packages/modeling/src/{rel}",
                    "test_name": f"{fn}_{idx}",
                    "kind": "polyhedral",
                    "ops": [{"op": "box", "out": "b", "x": cx - 0.5 * dx, "y": cy - 0.5 * dy, "z": cz - 0.5 * dz, "dx": dx, "dy": dy, "dz": dz}],
                    "result": "b",
                    "upstream_expected": {},
                })
                idx += 1
        # Also extract union/subtract/intersect of two cuboids in boolean tests!
        if "Geom3.test.js" in rel:
            op_map = {"unionGeom3.test.js": "union", "subtractGeom3.test.js": "diff", "intersectGeom3.test.js": "inter"}
            bop = op_map[os.path.basename(rel)]
            c_list = []
            for m in re.finditer(r'cuboid\(\s*\{([^}]*)\}\s*\)', txt):
                body = m.group(1)
                sm = re.search(r'size\s*:\s*\[([^\]]+)\]', body)
                cm = re.search(r'center\s*:\s*\[([^\]]+)\]', body)
                dx, dy, dz = [float(x.strip()) for x in sm.group(1).split(",")] if sm else [2.0, 2.0, 2.0]
                cx, cy, cz = [float(x.strip()) for x in cm.group(1).split(",")] if cm else [0.0, 0.0, 0.0]
                c_list.append((cx - 0.5 * dx, cy - 0.5 * dy, cz - 0.5 * dz, dx, dy, dz))
            if len(c_list) >= 2:
                a, b = c_list[0], c_list[1]
                out.append({
                    "id": f"jscad/{rel}::bool_cuboids",
                    "source_cad": "JSCAD",
                    "repo": "jscad/OpenJSCAD.org",
                    "commit": sha,
                    "file": f"packages/modeling/src/{rel}",
                    "test_name": "bool_cuboids",
                    "kind": "polyhedral",
                    "ops": [
                        {"op": "box", "out": "a", "x": a[0], "y": a[1], "z": a[2], "dx": a[3], "dy": a[4], "dz": a[5]},
                        {"op": "box", "out": "b", "x": b[0], "y": b[1], "z": b[2], "dx": b[3], "dy": b[4], "dz": b[5]},
                        {"op": bop, "out": "res", "a": "a", "b": "b"},
                    ],
                    "result": "res",
                    "upstream_expected": {},
                })
    return out


def main() -> None:
    all_tests: list[dict[str, Any]] = []
    for name, fn in [
        ("build123d", harvest_build123d),
        ("CadQuery", harvest_cadquery),
        ("FreeCAD", harvest_freecad),
        ("Truck", harvest_truck),
        ("Manifold", harvest_manifold),
        ("OpenSCAD", harvest_openscad),
        ("JSCAD", harvest_jscad),
    ]:
        items = fn()
        np_ = sum(1 for r in items if r["kind"] == "polyhedral")
        nc_ = sum(1 for r in items if r["kind"] == "curved_analytic")
        print(f"  {name:12s}: total={len(items):4d} (polyhedral={np_:4d}, curved_analytic={nc_:4d})")
        all_tests.extend(items)

    out_path = os.path.join(SCR, "harvest_other_cads.jsonl")
    with open(out_path, "w") as wf:
        for r in all_tests:
            wf.write(json.dumps(r) + "\n")
    print(f"TOTAL non-OCCT harvested: {len(all_tests)}")


if __name__ == "__main__":
    main()
