# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Parametric Part::FeaturePython objects backed by the Kernel-Verified Exact Algebraic
B-Rep engine (x86-64 machine code + OCCT 7.9.2 TopoDS_Shape bridge).
"""
from __future__ import annotations

import FreeCAD

import verified_brep_api as api

NF_NAME_TO_ENUM = {
    "Q": api.BREP_NF_Q,
    "SQRT2": api.BREP_NF_SQRT2,
    "SQRT3": api.BREP_NF_SQRT3,
    "SQRT2_SQRT3": api.BREP_NF_SQRT2_SQRT3,
}


def _ensure_common_props(obj, default_fid: int = 1, default_segs: int = 16) -> None:
    if not hasattr(obj, "FeatureID"):
        obj.addProperty("App::PropertyInteger", "FeatureID", "VerifiedBRep", "Deterministic TNP creator feature ID").FeatureID = default_fid
    if not hasattr(obj, "CurveSegs"):
        obj.addProperty("App::PropertyInteger", "CurveSegs", "VerifiedBRep", "Curve tessellation segments per quadrant").CurveSegs = default_segs
    if not hasattr(obj, "CertRC"):
        obj.addProperty("App::PropertyInteger", "CertRC", "Verification", "Live 5-part brep_cert_check status (1 = BREP_OK)")
        obj.setEditorMode("CertRC", 1)
    if not hasattr(obj, "LineageRC"):
        obj.addProperty("App::PropertyInteger", "LineageRC", "Verification", "Live x86-64 toponame_check_lineage status (1 = BREP_OK)")
        obj.setEditorMode("LineageRC", 1)
    if not hasattr(obj, "SortedRC"):
        obj.addProperty("App::PropertyInteger", "SortedRC", "Verification", "Live x86-64 toponame_map_check_sorted status (1 = BREP_OK)")
        obj.setEditorMode("SortedRC", 1)
    if not hasattr(obj, "ExactVolume"):
        obj.addProperty("App::PropertyFloat", "ExactVolume", "Verification", "Exact Gauss-Green volume of verified shell")
        obj.setEditorMode("ExactVolume", 1)
    if not hasattr(obj, "VerifiedFaceCount"):
        obj.addProperty("App::PropertyInteger", "VerifiedFaceCount", "Verification", "Exact B-Rep face count")
        obj.setEditorMode("VerifiedFaceCount", 1)
    if not hasattr(obj, "VerifiedSheetCount"):
        obj.addProperty("App::PropertyInteger", "VerifiedSheetCount", "Verification", "Exact B-Rep closed sheet count")
        obj.setEditorMode("VerifiedSheetCount", 1)
    if not hasattr(obj, "WatertightOK"):
        obj.addProperty("App::PropertyBool", "WatertightOK", "Verification", "Live x86-64 check_mesh_watertight verdict")
        obj.setEditorMode("WatertightOK", 1)
    if not hasattr(obj, "OcctValid"):
        obj.addProperty("App::PropertyBool", "OcctValid", "Verification", "OCCT 7.9.2 BRepCheck_Analyzer validity")
        obj.setEditorMode("OcctValid", 1)
    if not hasattr(obj, "TopoNameMap"):
        obj.addProperty("App::PropertyStringList", "TopoNameMap", "TNP", "Persistent algebraic BrepTopoName element list")
        obj.setEditorMode("TopoNameMap", 1)
    if not hasattr(obj, "TopoNameX64Json"):
        obj.addProperty("App::PropertyString", "TopoNameX64Json", "TNP", "Serialized BrepX64TopoName table")
        obj.setEditorMode("TopoNameX64Json", 1)
    if not hasattr(obj, "X64Calls"):
        obj.addProperty("App::PropertyInteger", "X64Calls", "Verification", "Cumulative verified x86-64 kernel calls")
        obj.setEditorMode("X64Calls", 1)


def _commit_verified_shape(obj, vsh: api.VerifiedShape) -> None:
    ctx = api.get_context()
    if vsh.cert_rc != api.BREP_OK:
        raise RuntimeError(f"{obj.Name}: brep_cert_check failed (rc={vsh.cert_rc})")
    if vsh.sorted_rc != api.BREP_OK:
        raise RuntimeError(f"{obj.Name}: x86-64 toponame_map_check_sorted failed (rc={vsh.sorted_rc})")
    if vsh.lineage_rc != api.BREP_OK:
        raise RuntimeError(f"{obj.Name}: x86-64 toponame_check_lineage failed (rc={vsh.lineage_rc})")

    segs = max(4, int(obj.CurveSegs))
    wt_ok = vsh.verify_mesh_watertight(curve_segs=segs, ctx=ctx)
    fc_shape, occ_valid = vsh.to_freecad_shape(curve_segs=segs, ctx=ctx)
    api.register_live_shape(obj, vsh)

    obj.Shape = fc_shape
    obj.CertRC = int(vsh.cert_rc)
    obj.LineageRC = int(vsh.lineage_rc)
    obj.SortedRC = int(vsh.sorted_rc)
    obj.ExactVolume = float(vsh.exact_volume)
    obj.VerifiedFaceCount = int(vsh.num_faces)
    obj.VerifiedSheetCount = int(vsh.num_sheets)
    obj.WatertightOK = bool(wt_ok)
    obj.OcctValid = bool(occ_valid)
    obj.TopoNameMap = vsh.face_names()
    obj.TopoNameX64Json = vsh.x64_toponames_json()
    _st, tot_calls, _dist = ctx.get_stats()
    obj.X64Calls = int(tot_calls)


class _BaseVerifiedProxy:
    """Common serialization & lazy-rebuild base for VerifiedBRep FeaturePython proxies."""

    def dumps(self):
        return None

    def loads(self, state):
        return None

    def __getstate__(self):
        return None

    def __setstate__(self, state):
        return None

    def _build_shape(self, obj) -> api.VerifiedShape:
        raise NotImplementedError

    def ensure_live_shape(self, obj) -> api.VerifiedShape:
        vsh = self._build_shape(obj)
        api.register_live_shape(obj, vsh)
        return vsh

    def execute(self, obj) -> None:
        vsh = self._build_shape(obj)
        _commit_verified_shape(obj, vsh)


class ViewProviderVerifiedBRep:
    def __init__(self, vobj):
        vobj.Proxy = self

    def attach(self, vobj):
        self.Object = vobj.Object

    def updateData(self, fp, prop):
        pass

    def getDisplayModes(self, vobj):
        return ["Flat Lines", "Shaded", "Wireframe"]

    def getDefaultDisplayMode(self):
        return "Flat Lines"

    def setDisplayMode(self, mode):
        return mode

    def onChanged(self, vobj, prop):
        pass

    def dumps(self):
        return None

    def loads(self, state):
        return None

    def __getstate__(self):
        return None

    def __setstate__(self, state):
        return None


def _attach_view_provider(obj) -> None:
    if FreeCAD.GuiUp and getattr(obj, "ViewObject", None) is not None:
        ViewProviderVerifiedBRep(obj.ViewObject)


class VerifiedBox(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=1, x0=0.0, y0=0.0, z0=0.0, x1=20.0, y1=20.0, z1=20.0, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloat", "X0", "Box", "Min X").X0 = float(x0)
        obj.addProperty("App::PropertyFloat", "Y0", "Box", "Min Y").Y0 = float(y0)
        obj.addProperty("App::PropertyFloat", "Z0", "Box", "Min Z").Z0 = float(z0)
        obj.addProperty("App::PropertyFloat", "X1", "Box", "Max X").X1 = float(x1)
        obj.addProperty("App::PropertyFloat", "Y1", "Box", "Max Y").Y1 = float(y1)
        obj.addProperty("App::PropertyFloat", "Z1", "Box", "Max Z").Z1 = float(z1)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_box(
            int(obj.FeatureID), obj.X0, obj.Y0, obj.Z0, obj.X1, obj.Y1, obj.Z1
        )


class VerifiedCylinder(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=2, cx=10.0, cy=10.0, z0=0.0, z1=20.0, radius=4.0, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloat", "CX", "Cylinder", "Center X").CX = float(cx)
        obj.addProperty("App::PropertyFloat", "CY", "Cylinder", "Center Y").CY = float(cy)
        obj.addProperty("App::PropertyFloat", "Z0", "Cylinder", "Bottom Z").Z0 = float(z0)
        obj.addProperty("App::PropertyFloat", "Z1", "Cylinder", "Top Z").Z1 = float(z1)
        obj.addProperty("App::PropertyFloat", "Radius", "Cylinder", "Radius").Radius = float(radius)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_cylinder(
            int(obj.FeatureID), obj.CX, obj.CY, obj.Z0, obj.Z1, obj.Radius
        )


class VerifiedSphere(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=3, cx=0.0, cy=0.0, cz=0.0, radius=10.0, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloat", "CX", "Sphere", "Center X").CX = float(cx)
        obj.addProperty("App::PropertyFloat", "CY", "Sphere", "Center Y").CY = float(cy)
        obj.addProperty("App::PropertyFloat", "CZ", "Sphere", "Center Z").CZ = float(cz)
        obj.addProperty("App::PropertyFloat", "Radius", "Sphere", "Radius").Radius = float(radius)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_sphere(
            int(obj.FeatureID), obj.CX, obj.CY, obj.CZ, obj.Radius
        )


class VerifiedCone(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=4, cx=0.0, cy=0.0, z_base=0.0, z_apex=20.0, r_base=10.0, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloat", "CX", "Cone", "Center X").CX = float(cx)
        obj.addProperty("App::PropertyFloat", "CY", "Cone", "Center Y").CY = float(cy)
        obj.addProperty("App::PropertyFloat", "ZBase", "Cone", "Base Z").ZBase = float(z_base)
        obj.addProperty("App::PropertyFloat", "ZApex", "Cone", "Apex Z").ZApex = float(z_apex)
        obj.addProperty("App::PropertyFloat", "RBase", "Cone", "Base Radius").RBase = float(r_base)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_cone(
            int(obj.FeatureID), obj.CX, obj.CY, obj.ZBase, obj.ZApex, obj.RBase
        )


class VerifiedTorus(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=5, r_major=10.0, r_minor=4.0, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloat", "RMajor", "Torus", "Major radius R").RMajor = float(r_major)
        obj.addProperty("App::PropertyFloat", "RMinor", "Torus", "Minor radius r").RMinor = float(r_minor)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_torus(int(obj.FeatureID), obj.RMajor, obj.RMinor)


class VerifiedWedge(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=6, poly_x=None, poly_y=None, z0=0.0, z1=10.0, curve_segs=12):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyFloatList", "PolyX", "Wedge", "CCW polygon X vertices").PolyX = list(poly_x or [0.0, 10.0, 0.0])
        obj.addProperty("App::PropertyFloatList", "PolyY", "Wedge", "CCW polygon Y vertices").PolyY = list(poly_y or [0.0, 0.0, 10.0])
        obj.addProperty("App::PropertyFloat", "Z0", "Wedge", "Bottom Z").Z0 = float(z0)
        obj.addProperty("App::PropertyFloat", "Z1", "Wedge", "Top Z").Z1 = float(z1)

    def _build_shape(self, obj) -> api.VerifiedShape:
        return api.VerifiedShape.make_wedge(
            int(obj.FeatureID), list(obj.PolyX), list(obj.PolyY), obj.Z0, obj.Z1
        )


class VerifiedTransformZ(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=7, base_obj=None, nf_kind="SQRT3", deg_mul_15=4, curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyLink", "Base", "Transform", "Input verified feature").Base = base_obj
        obj.addProperty("App::PropertyEnumeration", "NFKind", "Transform", "Exact algebraic number field").NFKind = [
            "Q", "SQRT2", "SQRT3", "SQRT2_SQRT3"
        ]
        obj.NFKind = nf_kind
        obj.addProperty("App::PropertyInteger", "DegMul15", "Transform", "Rotation angle in multiples of 15 degrees").DegMul15 = int(deg_mul_15)

    def _build_shape(self, obj) -> api.VerifiedShape:
        if obj.Base is None:
            raise RuntimeError(f"{obj.Name}: Base link is None")
        base_vsh = api.get_live_shape(obj.Base)
        if base_vsh is None:
            raise RuntimeError(f"{obj.Name}: Base {obj.Base.Name} has no verified shape")
        nf = NF_NAME_TO_ENUM.get(obj.NFKind, api.BREP_NF_Q)
        return base_vsh.transform_z(int(obj.FeatureID), nf, int(obj.DegMul15))


class VerifiedBoolean(_BaseVerifiedProxy):
    def __init__(self, obj, feature_id=10, base_obj=None, tool_obj=None, operation="Cut", curve_segs=16):
        obj.Proxy = self
        _ensure_common_props(obj, default_fid=feature_id, default_segs=curve_segs)
        obj.addProperty("App::PropertyLink", "Base", "Boolean", "Base verified feature (A)").Base = base_obj
        obj.addProperty("App::PropertyLink", "Tool", "Boolean", "Tool verified feature (B)").Tool = tool_obj
        obj.addProperty("App::PropertyEnumeration", "Operation", "Boolean", "Boolean operation").Operation = [
            "Fuse", "Cut", "Common"
        ]
        obj.Operation = operation
        obj.addProperty("App::PropertyFloat", "BoolMs", "Verification", "Exact Boolean runtime (ms)")
        obj.setEditorMode("BoolMs", 1)
        obj.addProperty("App::PropertyFloat", "CertMs", "Verification", "Live 5-part cert check runtime (ms)")
        obj.setEditorMode("CertMs", 1)

    def _build_shape(self, obj) -> api.VerifiedShape:
        if obj.Base is None or obj.Tool is None:
            raise RuntimeError(f"{obj.Name}: Base and Tool must be assigned")
        va = api.get_live_shape(obj.Base)
        vb = api.get_live_shape(obj.Tool)
        if va is None or vb is None:
            raise RuntimeError(f"{obj.Name}: Base/Tool missing verified shapes")
        ctx = api.get_context()
        op = str(obj.Operation)
        if op == "Fuse":
            vsh = api.VerifiedShape.fuse(int(obj.FeatureID), va, vb, ctx)
        elif op == "Cut":
            vsh = api.VerifiedShape.cut(int(obj.FeatureID), va, vb, ctx)
        elif op == "Common":
            vsh = api.VerifiedShape.common(int(obj.FeatureID), va, vb, ctx)
        else:
            raise ValueError(f"Unsupported VerifiedBoolean operation: {op}")
        obj.BoolMs = float(vsh.last_bool_ms)
        obj.CertMs = float(vsh.last_cert_ms)
        return vsh


# Convenience factory functions
def make_verified_box(doc, name, feature_id, x0, y0, z0, x1, y1, z1, curve_segs=16):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedBox(obj, feature_id, x0, y0, z0, x1, y1, z1, curve_segs)
    _attach_view_provider(obj)
    return obj


def make_verified_cylinder(doc, name, feature_id, cx, cy, z0, z1, radius, curve_segs=16):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedCylinder(obj, feature_id, cx, cy, z0, z1, radius, curve_segs)
    _attach_view_provider(obj)
    return obj


def make_verified_sphere(doc, name, feature_id, cx, cy, cz, radius, curve_segs=16):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedSphere(obj, feature_id, cx, cy, cz, radius, curve_segs)
    _attach_view_provider(obj)
    return obj


def make_verified_wedge(doc, name, feature_id, poly_x, poly_y, z0, z1, curve_segs=12):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedWedge(obj, feature_id, poly_x, poly_y, z0, z1, curve_segs)
    _attach_view_provider(obj)
    return obj


def make_verified_transform_z(doc, name, feature_id, base_obj, nf_kind, deg_mul_15, curve_segs=16):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedTransformZ(obj, feature_id, base_obj, nf_kind, deg_mul_15, curve_segs)
    _attach_view_provider(obj)
    return obj


def make_verified_boolean(doc, name, feature_id, base_obj, tool_obj, operation, curve_segs=16):
    obj = doc.addObject("Part::FeaturePython", name)
    VerifiedBoolean(obj, feature_id, base_obj, tool_obj, operation, curve_segs)
    _attach_view_provider(obj)
    return obj
