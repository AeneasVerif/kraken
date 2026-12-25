#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
"""Faithful Draw-Test-Harness TCL parser for OpenCASCADE (OCCT) self-contained B-Rep tests."""
from __future__ import annotations

import json
import math
import os
import re
from typing import Any

SCR = os.environ.get("CAD_CONFORMANCE_DIR", "/tmp/leanqbe_cad_conformance")
REPOS = os.path.join(SCR, "repos")
OCCT_ROOT = os.path.join(REPOS, "occt/tests")
OCCT_SHA = "bac839866419"


def eval_tcl_expr(tok: str, env: dict[str, float]) -> float:
    s = tok.strip().strip('"').strip("{}")

    def sub_var(m: re.Match[str]) -> str:
        name = m.group(1) or m.group(2)
        if name in env:
            return f"({env[name]!r})"
        raise ValueError(f"unknown var {name}")

    s = re.sub(r'\$\{([A-Za-z_]\w*)\}|\$([A-Za-z_]\w*)', sub_var, s)

    def sub_ident(m: re.Match[str]) -> str:
        ident = m.group(0)
        if ident in ("pi", "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "abs", "pow", "exp", "log"):
            return ident
        if ident in env:
            return f"({env[ident]!r})"
        return ident

    s = re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b', sub_ident, s)
    ns = {
        "__builtins__": {},
        "pi": math.pi,
        "sqrt": math.sqrt,
        "sin": math.sin,
        "cos": math.cos,
        "tan": math.tan,
        "asin": math.asin,
        "acos": math.acos,
        "atan": math.atan,
        "atan2": math.atan2,
        "abs": abs,
        "pow": pow,
        "exp": math.exp,
        "log": math.log,
    }
    return float(eval(s, ns, {}))


def split_tcl_tokens(line: str) -> list[str]:
    out: list[str] = []
    i = 0
    n = len(line)
    while i < n:
        while i < n and line[i].isspace():
            i += 1
        if i >= n or line[i] == "#":
            break
        if line[i] == "[":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if line[j] == "[":
                    depth += 1
                elif line[j] == "]":
                    depth -= 1
                j += 1
            out.append(line[i:j])
            i = j
        elif line[i] == '"':
            j = i + 1
            while j < n and line[j] != '"':
                j += 1
            out.append(line[i + 1 : j])
            i = j + 1
        elif line[i] == "{":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if line[j] == "{":
                    depth += 1
                elif line[j] == "}":
                    depth -= 1
                j += 1
            out.append(line[i + 1 : j - 1])
            i = j
        else:
            j = i
            while j < n and not line[j].isspace():
                j += 1
            out.append(line[i:j])
            i = j
    return out


def parse_occt_profile(toks: list[str], env: dict[str, float]) -> tuple[list[list[float]] | None, str]:
    """Parse OCCT Draw `profile name [p nx ny nz ux uy uz] [o ox oy oz] [f x0 y0] [x dx | y dy | l dx dy]...`
    Strictly straight-segment closed polygonal profiles (rejects `c` circular arcs)."""
    # Default frame: origin (0,0,0), normal (0,0,1), Xdir (1,0,0), Ydir (0,1,0)
    ox, oy, oz = 0.0, 0.0, 0.0
    nx, ny, nz = 0.0, 0.0, 1.0
    ux, uy, uz = 1.0, 0.0, 0.0
    vx, vy, vz = 0.0, 1.0, 0.0
    cx, cy = 0.0, 0.0
    pts2d: list[tuple[float, float]] = [(0.0, 0.0)]
    started = False
    i = 2
    while i < len(toks):
        op = toks[i].lower()
        if op == "o":
            if i + 3 >= len(toks):
                return None, "profile_o_arity"
            ox, oy, oz = [eval_tcl_expr(toks[i + k], env) for k in (1, 2, 3)]
            i += 4
        elif op == "p":
            if i + 6 >= len(toks):
                return None, "profile_p_arity"
            nx, ny, nz = [eval_tcl_expr(toks[i + k], env) for k in (1, 2, 3)]
            ux, uy, uz = [eval_tcl_expr(toks[i + k], env) for k in (4, 5, 6)]
            nl = math.sqrt(nx * nx + ny * ny + nz * nz)
            ul = math.sqrt(ux * ux + uy * uy + uz * uz)
            if nl < 1e-12 or ul < 1e-12:
                return None, "profile_p_deg"
            nx, ny, nz = nx / nl, ny / nl, nz / nl
            ux, uy, uz = ux / ul, uy / ul, uz / ul
            vx = ny * uz - nz * uy
            vy = nz * ux - nx * uz
            vz = nx * uy - ny * ux
            i += 7
        elif op == "f":
            if i + 2 >= len(toks):
                return None, "profile_f_arity"
            cx, cy = eval_tcl_expr(toks[i + 1], env), eval_tcl_expr(toks[i + 2], env)
            pts2d = [(cx, cy)]
            started = True
            i += 3
        elif op == "x":
            if i + 1 >= len(toks):
                return None, "profile_x_arity"
            cx += eval_tcl_expr(toks[i + 1], env)
            pts2d.append((cx, cy))
            started = True
            i += 2
        elif op == "y":
            if i + 1 >= len(toks):
                return None, "profile_y_arity"
            cy += eval_tcl_expr(toks[i + 1], env)
            pts2d.append((cx, cy))
            started = True
            i += 2
        elif op == "l":
            if i + 2 >= len(toks):
                return None, "profile_l_arity"
            cx += eval_tcl_expr(toks[i + 1], env)
            cy += eval_tcl_expr(toks[i + 2], env)
            pts2d.append((cx, cy))
            started = True
            i += 3
        elif op == "t":
            if i + 2 >= len(toks):
                return None, "profile_t_arity"
            cx += eval_tcl_expr(toks[i + 1], env)
            cy += eval_tcl_expr(toks[i + 2], env)
            pts2d.append((cx, cy))
            started = True
            i += 3
        else:
            return None, f"profile_op_{op}"
    if not started or len(pts2d) < 3:
        return None, "profile_short"
    # Remove closing duplicate vertex if present
    if math.hypot(pts2d[-1][0] - pts2d[0][0], pts2d[-1][1] - pts2d[0][1]) < 1e-9:
        pts2d.pop()
    if len(pts2d) < 3:
        return None, "profile_short2"
    pts3d = [[ox + x * ux + y * vx, oy + x * uy + y * vy, oz + x * uz + y * vz] for x, y in pts2d]
    return pts3d, "ok"


def parse_occt_script(rel_path: str, txt: str) -> tuple[dict[str, Any] | None, str]:
    if "locate_data_file" in txt or re.search(r'\brestore\b', txt):
        return None, "external_brep"
    if re.search(r'^\s*(nurbsconvert|bezier|bspline|pipe|thrusections|loft|offset|blend|fillet|chamf|revol|sewing|halfspace|explode|foreach|for|proc)\b', txt, re.M):
        return None, "unsupported_cmd"

    txt = txt.replace("\\\n", " ")
    env: dict[str, float] = {}
    verts: dict[str, list[float]] = {}
    edges: dict[str, tuple[str, str]] = {}
    wires: dict[str, list[str]] = {}
    planes: dict[str, list[list[float]]] = {}
    shapes: set[str] = set()
    ops: list[dict[str, Any]] = []
    bop_pair: tuple[str, str] | None = None
    expected_s: float | None = None
    expected_v: float | None = None
    expected_empty: bool = False
    result_name: str | None = None
    has_curved = False

    for raw_line in txt.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        for sub in [s.strip() for s in line.split(";") if s.strip()]:
            if sub.startswith("#"):
                continue
            toks = split_tcl_tokens(sub)
            if not toks:
                continue
            cmd = toks[0]
            if cmd in (
                "puts", "checkview", "pload", "vinit", "vdisplay", "vfit", "clear",
                "smallview", "donly", "fit", "axo", "top", "front", "don", "erase",
                "display", "decho", "buginfo", "set_mem", "updatetolerance", "normals",
                "checkshape", "bopcheck", "checknbshapes", "checkmaxtol", "checksection",
                "bclearobjects", "bcleartools", "boptions", "bnondestructive",
                "bfuzzyvalue", "bopnews", "buseobb", "vsetdispmode", "bopargcheck",
                "checkreal", "checktrinfo", "incmesh", "vprops", "sprops", "lprops",
            ):
                continue
            if cmd in ("baddobjects", "baddtools", "bfillds", "if", "while"):
                return None, f"ctrl_or_bop:{cmd}"
            if cmd == "set":
                if len(toks) == 3:
                    val_tok = toks[2]
                    if val_tok.startswith("[expr") and val_tok.endswith("]"):
                        try:
                            env[toks[1]] = eval_tcl_expr(val_tok[5:-1].strip(), env)
                        except Exception:
                            pass
                    else:
                        try:
                            env[toks[1]] = eval_tcl_expr(val_tok, env)
                        except Exception:
                            pass
                continue
            if cmd == "dset":
                if len(toks) >= 3 and (len(toks) - 1) % 2 == 0:
                    try:
                        for k in range(1, len(toks), 2):
                            env[toks[k]] = eval_tcl_expr(toks[k + 1], env)
                    except Exception as e:
                        return None, f"dset_err:{e}"
                continue
            if cmd == "box":
                try:
                    name = toks[1]
                    if len(toks) == 5:
                        x, y, z = 0.0, 0.0, 0.0
                        dx, dy, dz = [eval_tcl_expr(t, env) for t in toks[2:5]]
                    elif len(toks) == 8:
                        x, y, z, dx, dy, dz = [eval_tcl_expr(t, env) for t in toks[2:8]]
                    else:
                        return None, f"box_arity_{len(toks)}"
                    if abs(dx) < 1e-12 or abs(dy) < 1e-12 or abs(dz) < 1e-12:
                        return None, "zero_box"
                    # Normalize negative extents (valid in OCCT Draw!)
                    if dx < 0:
                        x += dx
                        dx = -dx
                    if dy < 0:
                        y += dy
                        dy = -dy
                    if dz < 0:
                        z += dz
                        dz = -dz
                    ops.append({"op": "box", "out": name, "x": x, "y": y, "z": z, "dx": dx, "dy": dy, "dz": dz})
                    shapes.add(name)
                except Exception as e:
                    return None, f"box_err:{e}"
                continue
            if cmd == "profile":
                try:
                    pts3d, st = parse_occt_profile(toks, env)
                    if pts3d is None:
                        return None, st
                    planes[toks[1]] = pts3d
                except Exception as e:
                    return None, f"profile_err:{e}"
                continue
            if cmd == "vertex":
                if len(toks) == 5:
                    try:
                        verts[toks[1]] = [eval_tcl_expr(t, env) for t in toks[2:5]]
                    except Exception as e:
                        return None, f"vertex_err:{e}"
                else:
                    return None, f"vertex_arity_{len(toks)}"
                continue
            if cmd == "edge":
                if len(toks) == 4 and toks[2] in verts and toks[3] in verts:
                    edges[toks[1]] = (toks[2], toks[3])
                else:
                    return None, "non_segment_edge"
                continue
            if cmd == "wire":
                if len(toks) >= 4 and all(e in edges for e in toks[2:]):
                    wires[toks[1]] = toks[2:]
                else:
                    return None, "complex_wire"
                continue
            if cmd == "mkplane":
                if len(toks) >= 3 and toks[2] in wires:
                    es = wires[toks[2]]
                    # Try both edge orientations for edge 0
                    pts_ok = None
                    for start_flip in (False, True):
                        e0 = edges[es[0]]
                        cur_v = e0[1] if start_flip else e0[0]
                        nxt_v = e0[0] if start_flip else e0[1]
                        pts = [verts[cur_v]]
                        good = True
                        for ei in range(1, len(es)):
                            u, v = edges[es[ei]]
                            if u == nxt_v:
                                pts.append(verts[u])
                                nxt_v = v
                            elif v == nxt_v:
                                pts.append(verts[v])
                                nxt_v = u
                            else:
                                good = False
                                break
                        if good and nxt_v == cur_v:
                            pts_ok = pts
                            break
                    if pts_ok is None:
                        return None, "wire_chain_order"
                    planes[toks[1]] = pts_ok
                else:
                    return None, "complex_mkplane"
                continue
            if cmd == "prism":
                if len(toks) == 6 and toks[2] in planes:
                    try:
                        vx, vy, vz = [eval_tcl_expr(t, env) for t in toks[3:6]]
                        ops.append({"op": "prism", "out": toks[1], "pts3d": planes[toks[2]], "vx": vx, "vy": vy, "vz": vz})
                        shapes.add(toks[1])
                    except Exception as e:
                        return None, f"prism_err:{e}"
                else:
                    return None, "complex_prism"
                continue
            if cmd == "pcylinder":
                try:
                    name = toks[1]
                    if len(toks) == 4:
                        r, h = eval_tcl_expr(toks[2], env), eval_tcl_expr(toks[3], env)
                        ops.append({"op": "cylinder", "out": name, "r": r, "h": h})
                        shapes.add(name)
                        has_curved = True
                    else:
                        return None, f"pcyl_arity_{len(toks)}"
                except Exception as e:
                    return None, f"pcyl_err:{e}"
                continue
            if cmd == "psphere":
                try:
                    name = toks[1]
                    if len(toks) == 3:
                        r = eval_tcl_expr(toks[2], env)
                        ops.append({"op": "sphere", "out": name, "r": r})
                        shapes.add(name)
                        has_curved = True
                    else:
                        return None, f"psph_arity_{len(toks)}"
                except Exception as e:
                    return None, f"psph_err:{e}"
                continue
            if cmd == "pcone":
                try:
                    name = toks[1]
                    if len(toks) == 5:
                        r1, r2, h = [eval_tcl_expr(t, env) for t in toks[2:5]]
                        ops.append({"op": "cone", "out": name, "r1": r1, "r2": r2, "h": h})
                        shapes.add(name)
                        has_curved = True
                    else:
                        return None, f"pcone_arity_{len(toks)}"
                except Exception as e:
                    return None, f"pcone_err:{e}"
                continue
            if cmd == "ptorus":
                try:
                    name = toks[1]
                    if len(toks) == 4:
                        rmaj, rmin = eval_tcl_expr(toks[2], env), eval_tcl_expr(toks[3], env)
                        ops.append({"op": "torus", "out": name, "rmaj": rmaj, "rmin": rmin})
                        shapes.add(name)
                        has_curved = True
                    else:
                        return None, f"ptorus_arity_{len(toks)}"
                except Exception as e:
                    return None, f"ptorus_err:{e}"
                continue
            if cmd == "ttranslate":
                if len(toks) == 5 and toks[1] in planes:
                    try:
                        dx, dy, dz = [eval_tcl_expr(t, env) for t in toks[2:5]]
                        planes[toks[1]] = [[p[0] + dx, p[1] + dy, p[2] + dz] for p in planes[toks[1]]]
                    except Exception as e:
                        return None, f"ttranslate_pl_err:{e}"
                elif len(toks) == 5 and toks[1] in shapes:
                    try:
                        dx, dy, dz = [eval_tcl_expr(t, env) for t in toks[2:5]]
                        ops.append({"op": "translate", "out": toks[1], "src": toks[1], "dx": dx, "dy": dy, "dz": dz})
                    except Exception as e:
                        return None, f"ttranslate_err:{e}"
                else:
                    return None, "ttranslate_unknown"
                continue
            if cmd == "trotate":
                if len(toks) == 9 and toks[1] in shapes:
                    try:
                        px, py, pz, ax, ay, az, deg = [eval_tcl_expr(t, env) for t in toks[2:9]]
                        ops.append({
                            "op": "rotate", "out": toks[1], "src": toks[1],
                            "px": px, "py": py, "pz": pz, "ax": ax, "ay": ay, "az": az, "deg": deg,
                        })
                    except Exception as e:
                        return None, f"trotate_err:{e}"
                else:
                    return None, "trotate_unknown"
                continue
            if cmd == "tcopy":
                if len(toks) == 3 and toks[1] in shapes:
                    ops.append({"op": "translate", "out": toks[2], "src": toks[1], "dx": 0.0, "dy": 0.0, "dz": 0.0})
                    shapes.add(toks[2])
                else:
                    return None, "tcopy_unknown"
                continue
            if cmd == "bop":
                if len(toks) == 3 and toks[1] in shapes and toks[2] in shapes:
                    bop_pair = (toks[1], toks[2])
                else:
                    return None, "bop_unknown"
                continue
            if cmd in ("bopfuse", "bopcut", "bopcommon", "boptuc"):
                if len(toks) == 2 and bop_pair is not None:
                    a, b = bop_pair
                    if cmd == "bopfuse":
                        ops.append({"op": "union", "out": toks[1], "a": a, "b": b})
                    elif cmd == "bopcut":
                        ops.append({"op": "diff", "out": toks[1], "a": a, "b": b})
                    elif cmd == "bopcommon":
                        ops.append({"op": "inter", "out": toks[1], "a": a, "b": b})
                    elif cmd == "boptuc":
                        ops.append({"op": "diff", "out": toks[1], "a": b, "b": a})
                    shapes.add(toks[1])
                    result_name = toks[1]
                else:
                    return None, f"{cmd}_err"
                continue
            if cmd in ("bfuse", "bcut", "bcommon"):
                if len(toks) == 4 and toks[2] in shapes and toks[3] in shapes:
                    op_map = {"bfuse": "union", "bcut": "diff", "bcommon": "inter"}
                    ops.append({"op": op_map[cmd], "out": toks[1], "a": toks[2], "b": toks[3]})
                    shapes.add(toks[1])
                    result_name = toks[1]
                else:
                    return None, f"{cmd}_err"
                continue
            if cmd == "checkprops":
                for idx in range(1, len(toks) - 1):
                    if toks[idx] == "-s":
                        if toks[idx + 1] == "empty":
                            expected_empty = True
                            expected_s = 0.0
                        else:
                            try:
                                expected_s = eval_tcl_expr(toks[idx + 1], env)
                            except Exception:
                                pass
                    elif toks[idx] == "-v":
                        if toks[idx + 1] == "empty":
                            expected_empty = True
                            expected_v = 0.0
                        else:
                            try:
                                expected_v = eval_tcl_expr(toks[idx + 1], env)
                            except Exception:
                                pass
                continue
            return None, f"unknown_cmd:{cmd}"

    if not ops or result_name is None:
        return None, "no_result"
    return {
        "id": f"occt/{rel_path}",
        "source_cad": "OCCT",
        "repo": "Open-Cascade-SAS/OCCT",
        "commit": OCCT_SHA,
        "file": f"tests/{rel_path}",
        "kind": "curved_analytic" if has_curved else "polyhedral",
        "ops": ops,
        "result": result_name,
        "upstream_expected": {
            "surface_area": expected_s,
            "volume": expected_v,
            "empty": expected_empty,
        },
    }, "ok"


def main() -> None:
    out_path = os.path.join(os.path.dirname(REPOS), "harvest_occt.jsonl")
    counts: dict[str, int] = {}
    parsed = []
    subdirs = [
        "boolean/bopfuse_simple",
        "boolean/bopcut_simple",
        "boolean/bopcommon_simple",
        "boolean/boptuc_simple",
        "boolean/bfuse_simple",
        "boolean/bcut_simple",
        "boolean/bcommon_simple",
        "bugs/modalg_1",
        "bugs/modalg_2",
        "bugs/modalg_5",
        "bugs/modalg_6",
        "bugs/modalg_7",
    ]
    for sub in subdirs:
        d = os.path.join(OCCT_ROOT, sub)
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if f in ("begin", "end", "parse.rules", "grids.list"):
                continue
            rel = f"{sub}/{f}"
            txt = open(os.path.join(d, f), errors="ignore").read()
            rec, status = parse_occt_script(rel, txt)
            counts[status] = counts.get(status, 0) + 1
            if rec is not None:
                parsed.append(rec)

    with open(out_path, "w") as wf:
        for r in parsed:
            wf.write(json.dumps(r) + "\n")

    n_poly = sum(1 for r in parsed if r["kind"] == "polyhedral")
    n_curved = sum(1 for r in parsed if r["kind"] == "curved_analytic")
    print(f"OCCT parsed: total={len(parsed)} (polyhedral={n_poly}, curved_analytic={n_curved})")
    print("Top status:", sorted(counts.items(), key=lambda x: -x[1])[:12])


if __name__ == "__main__":
    main()
