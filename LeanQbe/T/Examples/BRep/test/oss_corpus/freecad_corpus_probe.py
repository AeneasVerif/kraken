#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Headless FreeCAD 1.1.3 helper for the OSS CAD Corpus harness.

Supports two sub-modes (invoked via `PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd`):
  1. `verify-step`: Loads an AP214 STEP file exported by SolveSpace or Dune 3D
     and runs OCCT `BRepCheck` (`isValid()` / `check(False)`) + `BOPCheck`
     (`check(True)`), emitting structured JSON metrics.
  2. `probe-fcstd`: Loads a real `.FCStd` document in FreeCAD 1.1.3, collects
     stock OCCT `BRepCheck` & topology/volume diagnostics across active tip
     solids, and optionally loads `libverified_brep_fc.so` to replay supported
     Part CSG subgraphs (`Box`, `Cylinder`, `Sphere`, `Cone`, `Torus`,
     `Fuse`/`MultiFuse`, `Cut`, `Common`/`MultiCommon`) through LeanQbe's
     verified x86-64 B-Rep engine for live A/B comparison.

Configuration is passed via `OSS_CORPUS_FC_ARGS` JSON env var (to avoid
`freecadcmd` intercepting arbitrary CLI flags).
"""

from __future__ import annotations

import ctypes
import importlib.util
import io
import json
import math
import os
import sys
import time
import traceback
from contextlib import redirect_stdout
from typing import Any


def _honor_dont_write_bytecode() -> None:
    """Honor PYTHONDONTWRITEBYTECODE even under embedded freecadcmd."""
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


def _check_shape_occt(shape: Any, run_bop: bool = True) -> dict[str, Any]:
    """Run BRepCheck and optional BOPCheck on a FreeCAD Part.Shape."""
    if shape is None or shape.isNull():
        return {"null": True, "is_valid": False, "n_solids": 0, "n_shells": 0, "n_faces": 0, "volume": 0.0}

    is_valid = bool(shape.isValid())
    brep_msgs = ""
    try:
        buf = io.StringIO()
        with redirect_stdout(buf):
            shape.check(False)
        brep_msgs = buf.getvalue().strip()
    except Exception as exc:
        brep_msgs = f"EXCEPTION: {exc}"

    bop_msgs = ""
    bop_ok = True
    if run_bop:
        try:
            buf = io.StringIO()
            with redirect_stdout(buf):
                shape.check(True)
            bop_msgs = buf.getvalue().strip()
            bop_ok = (len(bop_msgs) == 0)
        except Exception as exc:
            bop_msgs = f"EXCEPTION: {exc}"
            bop_ok = False

    shells = list(getattr(shape, "Shells", []))
    closed_shells = sum(1 for sh in shells if getattr(sh, "isClosed", lambda: False)())
    vol = 0.0
    try:
        vol = float(shape.Volume)
    except Exception:
        vol = 0.0
    bbox = None
    try:
        bb = shape.BoundBox
        if bb.isValid():
            bbox = [bb.XMin, bb.YMin, bb.ZMin, bb.XMax, bb.YMax, bb.ZMax]
    except Exception:
        bbox = None

    return {
        "null": False,
        "is_valid": is_valid,
        "brep_check_ok": is_valid and (len(brep_msgs) == 0),
        "brep_check_msgs": brep_msgs[:400],
        "bop_check_ok": bop_ok,
        "bop_check_msgs": bop_msgs[:400],
        "n_solids": len(getattr(shape, "Solids", [])),
        "n_shells": len(shells),
        "n_closed_shells": closed_shells,
        "n_faces": len(getattr(shape, "Faces", [])),
        "n_edges": len(getattr(shape, "Edges", [])),
        "volume": vol,
        "bbox": bbox,
    }


def _mode_verify_step(cfg: dict[str, Any]) -> dict[str, Any]:
    import Part  # type: ignore

    step_path = cfg["step_path"]
    t0 = time.monotonic()
    sh = Part.read(step_path)
    res = _check_shape_occt(sh, run_bop=bool(cfg.get("run_bop", True)))
    res["ok"] = True
    res["step_path"] = step_path
    res["elapsed_ms"] = round((time.monotonic() - t0) * 1000.0, 2)
    return res


def _load_verified_so(so_path: str) -> Any:
    lib = ctypes.CDLL(so_path)
    c_void_p = ctypes.c_void_p
    c_u32 = ctypes.c_uint32
    c_u64 = ctypes.c_uint64
    c_int = ctypes.c_int
    c_dbl = ctypes.c_double

    lib.fc_ctx_create.restype = c_void_p
    lib.fc_ctx_destroy.argtypes = [c_void_p]
    lib.fc_exact_rat_selftest.restype = c_int
    lib.fc_shape_destroy.argtypes = [c_void_p]

    lib.fc_make_box.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_box.restype = c_void_p
    lib.fc_make_cylinder.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_cylinder.restype = c_void_p
    lib.fc_make_sphere.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_sphere.restype = c_void_p
    lib.fc_make_cone.argtypes = [c_u32, c_dbl, c_dbl, c_dbl, c_dbl, c_dbl]
    lib.fc_make_cone.restype = c_void_p
    lib.fc_make_torus.argtypes = [c_u32, c_dbl, c_dbl]
    lib.fc_make_torus.restype = c_void_p

    lib.fc_boolean_fuse.argtypes = [c_void_p, c_u32, c_void_p, c_void_p]
    lib.fc_boolean_fuse.restype = c_void_p
    lib.fc_boolean_cut.argtypes = [c_void_p, c_u32, c_void_p, c_void_p]
    lib.fc_boolean_cut.restype = c_void_p
    lib.fc_boolean_common.argtypes = [c_void_p, c_u32, c_void_p, c_void_p]
    lib.fc_boolean_common.restype = c_void_p

    lib.fc_shape_is_valid.argtypes = [c_void_p]
    lib.fc_shape_is_valid.restype = c_int
    lib.fc_shape_cert_rc.argtypes = [c_void_p]
    lib.fc_shape_cert_rc.restype = c_int
    lib.fc_shape_volume.argtypes = [c_void_p]
    lib.fc_shape_volume.restype = c_dbl
    lib.fc_shape_num_faces.argtypes = [c_void_p]
    lib.fc_shape_num_faces.restype = c_u32
    lib.fc_shape_num_sheets.argtypes = [c_void_p]
    lib.fc_shape_num_sheets.restype = c_u32
    lib.fc_ctx_get_stats.argtypes = [
        c_void_p,
        c_void_p,
        ctypes.POINTER(c_u64),
        ctypes.POINTER(c_u32),
    ]
    return lib


def _is_identity_rot(placement: Any) -> bool:
    rot = placement.Rotation
    angle = float(getattr(rot, "Angle", 0.0))
    return abs(angle) < 1e-7 or abs(angle - 2.0 * math.pi) < 1e-7


def _try_replay_verified_csg(doc: Any, so_path: str) -> dict[str, Any]:
    """Replay supported axis-aligned Part CSG subgraphs through libverified_brep_fc.so."""
    if not so_path or not os.path.isfile(so_path):
        return {"available": False, "reason": "libverified_brep_fc.so not found"}

    lib = _load_verified_so(so_path)
    selftest_rc = int(lib.fc_exact_rat_selftest())
    ctx = lib.fc_ctx_create()
    if not ctx:
        return {"available": False, "reason": "fc_ctx_create failed"}

    handles: dict[str, int] = {}
    replayed_nodes: list[dict[str, Any]] = []
    skipped_reasons: dict[str, int] = {}
    next_tag = [1]

    def bump_skip(reason: str) -> None:
        skipped_reasons[reason] = skipped_reasons.get(reason, 0) + 1

    def build_obj(obj: Any, depth: int = 0) -> int | None:
        if obj is None or depth > 32:
            return None
        name = obj.Name
        if name in handles:
            return handles[name]
        tid = obj.TypeId
        pl = getattr(obj, "Placement", None)
        tx = ty = tz = 0.0
        ident_rot = True
        if pl is not None:
            tx, ty, tz = float(pl.Base.x), float(pl.Base.y), float(pl.Base.z)
            ident_rot = _is_identity_rot(pl)

        tag = next_tag[0]
        next_tag[0] += 1
        ptr = None

        if tid == "Part::Box":
            if not ident_rot:
                bump_skip("Part::Box(rotated_placement)")
                return None
            lx, ly, lz = float(obj.Length), float(obj.Width), float(obj.Height)
            if lx > 0 and ly > 0 and lz > 0:
                ptr = lib.fc_make_box(tag, tx, ty, tz, tx + lx, ty + ly, tz + lz)
        elif tid == "Part::Cylinder":
            ang = float(getattr(obj, "Angle", 360.0))
            if not ident_rot:
                bump_skip("Part::Cylinder(rotated_placement)")
                return None
            if abs(ang - 360.0) > 1e-4:
                bump_skip("Part::Cylinder(partial_angle)")
                return None
            r, h = float(obj.Radius), float(obj.Height)
            if r > 0 and h > 0:
                ptr = lib.fc_make_cylinder(tag, tx, ty, tz, tz + h, r)
        elif tid == "Part::Sphere":
            r = float(obj.Radius)
            a1 = float(getattr(obj, "Angle1", -90.0))
            a2 = float(getattr(obj, "Angle2", 90.0))
            a3 = float(getattr(obj, "Angle3", 360.0))
            if (
                r > 0
                and abs(a1 - (-90.0)) < 1e-4
                and abs(a2 - 90.0) < 1e-4
                and abs(a3 - 360.0) < 1e-4
            ):
                ptr = lib.fc_make_sphere(tag, tx, ty, tz, r)
            else:
                bump_skip("Part::Sphere(partial)")
                return None
        elif tid == "Part::Cone":
            if not ident_rot:
                bump_skip("Part::Cone(rotated_placement)")
                return None
            r1, r2, h = float(obj.Radius1), float(obj.Radius2), float(obj.Height)
            ang = float(getattr(obj, "Angle", 360.0))
            if r1 > 0 and abs(r2) < 1e-7 and h > 0 and abs(ang - 360.0) < 1e-4:
                ptr = lib.fc_make_cone(tag, tx, ty, tz, tz + h, r1)
            else:
                bump_skip("Part::Cone(frustum_or_partial)")
                return None
        elif tid == "Part::Torus":
            if not ident_rot or abs(tx) > 1e-7 or abs(ty) > 1e-7 or abs(tz) > 1e-7:
                bump_skip("Part::Torus(non_origin_placement)")
                return None
            r1, r2 = float(obj.Radius1), float(obj.Radius2)
            a1 = float(getattr(obj, "Angle1", -180.0))
            a2 = float(getattr(obj, "Angle2", 180.0))
            a3 = float(getattr(obj, "Angle3", 360.0))
            if (
                r1 > r2 > 0
                and abs(a1 - (-180.0)) < 1e-4
                and abs(a2 - 180.0) < 1e-4
                and abs(a3 - 360.0) < 1e-4
            ):
                ptr = lib.fc_make_torus(tag, r1, r2)
            else:
                bump_skip("Part::Torus(partial_angle)")
                return None
        elif tid == "Part::Fuse":
            if not ident_rot or abs(tx) > 1e-7 or abs(ty) > 1e-7 or abs(tz) > 1e-7:
                bump_skip("Part::Fuse(placement)")
                return None
            a = build_obj(getattr(obj, "Base", None), depth + 1)
            b = build_obj(getattr(obj, "Tool", None), depth + 1)
            if a and b:
                ptr = lib.fc_boolean_fuse(ctx, tag, a, b)
        elif tid == "Part::Cut":
            if not ident_rot or abs(tx) > 1e-7 or abs(ty) > 1e-7 or abs(tz) > 1e-7:
                bump_skip("Part::Cut(placement)")
                return None
            a = build_obj(getattr(obj, "Base", None), depth + 1)
            b = build_obj(getattr(obj, "Tool", None), depth + 1)
            if a and b:
                ptr = lib.fc_boolean_cut(ctx, tag, a, b)
        elif tid == "Part::Common":
            if not ident_rot or abs(tx) > 1e-7 or abs(ty) > 1e-7 or abs(tz) > 1e-7:
                bump_skip("Part::Common(placement)")
                return None
            a = build_obj(getattr(obj, "Base", None), depth + 1)
            b = build_obj(getattr(obj, "Tool", None), depth + 1)
            if a and b:
                ptr = lib.fc_boolean_common(ctx, tag, a, b)
        elif tid in ("Part::MultiFuse", "Part::MultiCommon"):
            if not ident_rot or abs(tx) > 1e-7 or abs(ty) > 1e-7 or abs(tz) > 1e-7:
                bump_skip(f"{tid}(placement)")
                return None
            children = list(getattr(obj, "Shapes", []))
            if len(children) >= 2:
                built = [build_obj(c, depth + 1) for c in children]
                if all(built):
                    acc = built[0]
                    owned_temps: list[int] = []
                    try:
                        for nxt in built[1:]:
                            op_fn = (
                                lib.fc_boolean_fuse
                                if tid == "Part::MultiFuse"
                                else lib.fc_boolean_common
                            )
                            res_p = op_fn(ctx, next_tag[0], acc, nxt)
                            next_tag[0] += 1
                            if not res_p:
                                acc = None
                                break
                            owned_temps.append(res_p)
                            acc = res_p
                        ptr = acc
                    finally:
                        # Destroy every intermediate temp (and ALL temps if final ptr is None).
                        to_free = owned_temps[:-1] if ptr else owned_temps
                        for tmp in to_free:
                            lib.fc_shape_destroy(tmp)
        else:
            if tid.startswith(("Part::", "PartDesign::")):
                bump_skip(tid)
            return None

        if ptr:
            handles[name] = ptr
            valid = bool(lib.fc_shape_is_valid(ptr))
            cert_rc = int(lib.fc_shape_cert_rc(ptr))
            v_vol = float(lib.fc_shape_volume(ptr))
            v_faces = int(lib.fc_shape_num_faces(ptr))
            occt_vol = None
            try:
                sh = getattr(obj, "Shape", None)
                if sh is not None and not sh.isNull():
                    occt_vol = float(sh.Volume)
            except Exception:
                pass
            vol_rel_err = None
            if occt_vol is not None and abs(occt_vol) > 1e-9:
                vol_rel_err = abs(v_vol - occt_vol) / abs(occt_vol)
            replayed_nodes.append(
                {
                    "name": name,
                    "type": tid,
                    "valid": valid,
                    "cert_rc": cert_rc,
                    "verified_volume": round(v_vol, 6),
                    "occt_volume": round(occt_vol, 6) if occt_vol is not None else None,
                    "vol_rel_err": round(vol_rel_err, 6) if vol_rel_err is not None else None,
                    "verified_faces": v_faces,
                }
            )
            return ptr
        return None

    total_calls = ctypes.c_uint64(0)
    distinct_calls = ctypes.c_uint32(0)
    try:
        for obj in doc.Objects:
            if obj.TypeId in (
                "Part::Box",
                "Part::Cylinder",
                "Part::Sphere",
                "Part::Cone",
                "Part::Torus",
                "Part::Fuse",
                "Part::Cut",
                "Part::Common",
                "Part::MultiFuse",
                "Part::MultiCommon",
            ):
                build_obj(obj)
            elif obj.TypeId.startswith(("Part::", "PartDesign::")):
                bump_skip(obj.TypeId)

        lib.fc_ctx_get_stats(ctx, None, ctypes.byref(total_calls), ctypes.byref(distinct_calls))
    finally:
        for ptr in handles.values():
            lib.fc_shape_destroy(ptr)
        lib.fc_ctx_destroy(ctx)

    n_bools_replayed = sum(
        1
        for n in replayed_nodes
        if n["type"] in ("Part::Fuse", "Part::Cut", "Part::Common", "Part::MultiFuse", "Part::MultiCommon")
    )
    n_vol_matched = sum(
        1
        for n in replayed_nodes
        if n["vol_rel_err"] is not None and n["vol_rel_err"] <= 1e-3 and n["valid"]
    )
    return {
        "available": True,
        "exact_rat_selftest_rc": selftest_rc,
        "replayed_nodes": len(replayed_nodes),
        "replayed_booleans": n_bools_replayed,
        "volume_matched_nodes": n_vol_matched,
        "verified_x64_calls": int(total_calls.value),
        "distinct_x64_fns": int(distinct_calls.value),
        "skipped_ops": skipped_reasons,
        "sample_replayed": replayed_nodes[:12],
    }


def _mode_probe_fcstd(cfg: dict[str, Any]) -> dict[str, Any]:
    import FreeCAD  # type: ignore

    fcstd_path = cfg["fcstd_path"]
    so_path = cfg.get("so_path", "")
    t0 = time.monotonic()

    doc = FreeCAD.openDocument(fcstd_path)
    try:
        # Collect root / tip shapes (objects with no OutList parents that hold a Shape,
        # plus PartDesign::Body tips).
        referenced: set[str] = set()
        for obj in doc.Objects:
            for ch in getattr(obj, "OutList", []):
                referenced.add(ch.Name)

        root_solids: list[dict[str, Any]] = []
        type_counts: dict[str, int] = {}
        for obj in doc.Objects:
            tid = obj.TypeId
            type_counts[tid] = type_counts.get(tid, 0) + 1
            is_body = tid == "PartDesign::Body"
            is_root = obj.Name not in referenced
            if not (is_body or is_root):
                continue
            sh = getattr(obj, "Shape", None)
            if sh is None or sh.isNull():
                continue
            if len(getattr(sh, "Solids", [])) == 0 and len(getattr(sh, "Faces", [])) == 0:
                continue
            st = _check_shape_occt(sh, run_bop=False)
            st["name"] = obj.Name
            st["type"] = tid
            root_solids.append(st)

        # Fallback: if all shapes are referenced (e.g., inside a Part container), check Part::Feature with Solids > 0
        if not root_solids:
            for obj in doc.Objects:
                sh = getattr(obj, "Shape", None)
                if sh is not None and not sh.isNull() and len(getattr(sh, "Solids", [])) > 0:
                    st = _check_shape_occt(sh, run_bop=False)
                    st["name"] = obj.Name
                    st["type"] = obj.TypeId
                    root_solids.append(st)
                    if len(root_solids) >= 8:
                        break

        verified_replay = _try_replay_verified_csg(doc, so_path)
        all_valid = bool(root_solids) and all(s.get("is_valid", False) for s in root_solids)
        total_vol = sum(s.get("volume", 0.0) for s in root_solids)
        total_faces = sum(s.get("n_faces", 0) for s in root_solids)
        total_solids = sum(s.get("n_solids", 0) for s in root_solids)

        return {
            "ok": True,
            "fcstd_path": fcstd_path,
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "object_count": len(doc.Objects),
            "type_counts": type_counts,
            "occt_root_count": len(root_solids),
            "occt_all_valid": all_valid,
            "occt_total_solids": total_solids,
            "occt_total_faces": total_faces,
            "occt_total_volume": round(total_vol, 6),
            "occt_roots": root_solids[:10],
            "verified_replay": verified_replay,
        }
    finally:
        FreeCAD.closeDocument(doc.Name)


def _main() -> int:
    raw_cfg = os.environ.get("OSS_CORPUS_FC_ARGS", "")
    if not raw_cfg:
        payload = json.dumps({"ok": False, "error": "OSS_CORPUS_FC_ARGS env var missing"})
        print("OSS_CORPUS_JSON:" + payload)
        return 2
    try:
        cfg = json.loads(raw_cfg)
        if not isinstance(cfg, dict):
            raise ValueError("OSS_CORPUS_FC_ARGS must decode to a JSON object")
    except Exception as exc:
        payload = json.dumps({"ok": False, "error": f"Invalid OSS_CORPUS_FC_ARGS JSON: {exc}"})
        print("OSS_CORPUS_JSON:" + payload)
        return 1

    mode = cfg.get("mode", "")
    out_file = cfg.get("out_json", "")
    try:
        if mode == "verify-step":
            res = _mode_verify_step(cfg)
        elif mode == "probe-fcstd":
            res = _mode_probe_fcstd(cfg)
        else:
            res = {"ok": False, "error": f"Unknown mode: {mode}"}
    except Exception as exc:
        res = {"ok": False, "error": str(exc), "traceback": traceback.format_exc()[-800:]}

    payload = json.dumps(res)
    if out_file:
        with open(out_file, "w", encoding="utf-8") as fp:
            fp.write(payload + "\n")
    print("OSS_CORPUS_JSON:" + payload)
    return 0 if res.get("ok") else 1


# FreeCAD 1.1.3 `freecadcmd <script.py>` executes the module under its stem
# name (`"freecad_corpus_probe"`), NOT `"__main__"`. Trigger automatically
# whenever `OSS_CORPUS_FC_ARGS` is provided in the environment.
if __name__ == "__main__" or os.environ.get("OSS_CORPUS_FC_ARGS"):
    rc = _main()
    if __name__ == "__main__":
        raise SystemExit(rc)
    elif rc != 0:
        sys.exit(rc)
