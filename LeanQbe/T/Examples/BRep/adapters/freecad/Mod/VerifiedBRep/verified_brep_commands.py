# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Interactive FreeCAD GUI commands for the VerifiedBRepWorkbench.
"""
from __future__ import annotations

import FreeCAD
import FreeCADGui

import verified_brep_api as api
import verified_brep_features as feat


def _next_feature_id(doc) -> int:
    mx = 0
    for o in doc.Objects:
        if hasattr(o, "FeatureID"):
            mx = max(mx, int(o.FeatureID))
    return mx + 1


class _CmdCreateBox:
    def GetResources(self):
        return {
            "MenuText": "Verified Box",
            "ToolTip": "Create an exact Verified B-Rep Box primitive",
        }

    def IsActive(self):
        return FreeCAD.ActiveDocument is not None

    def Activated(self):
        doc = FreeCAD.ActiveDocument
        fid = _next_feature_id(doc)
        feat.make_verified_box(doc, "VerifiedBox", fid, 0, 0, 0, 20, 20, 20)
        doc.recompute()


class _CmdCreateCylinder:
    def GetResources(self):
        return {
            "MenuText": "Verified Cylinder",
            "ToolTip": "Create an exact Verified B-Rep Cylinder primitive",
        }

    def IsActive(self):
        return FreeCAD.ActiveDocument is not None

    def Activated(self):
        doc = FreeCAD.ActiveDocument
        fid = _next_feature_id(doc)
        feat.make_verified_cylinder(doc, "VerifiedCylinder", fid, 10, 10, 0, 20, 4)
        doc.recompute()


class _CmdCreateSphere:
    def GetResources(self):
        return {
            "MenuText": "Verified Sphere",
            "ToolTip": "Create an exact Verified B-Rep Sphere primitive",
        }

    def IsActive(self):
        return FreeCAD.ActiveDocument is not None

    def Activated(self):
        doc = FreeCAD.ActiveDocument
        fid = _next_feature_id(doc)
        feat.make_verified_sphere(doc, "VerifiedSphere", fid, 10, 10, 10, 4)
        doc.recompute()


class _CmdBooleanBase:
    OP = "Fuse"
    TITLE = "Verified Fuse"
    TIP = "Exact Boolean Fuse with live 5-part x86-64 brep_cert_check"

    def GetResources(self):
        return {"MenuText": self.TITLE, "ToolTip": self.TIP}

    def IsActive(self):
        return FreeCAD.ActiveDocument is not None and len(FreeCADGui.Selection.getSelection()) >= 2

    def Activated(self):
        doc = FreeCAD.ActiveDocument
        sel = FreeCADGui.Selection.getSelection()
        if len(sel) < 2:
            FreeCAD.Console.PrintError(f"{self.TITLE}: Select two VerifiedBRep objects.\n")
            return
        fid = _next_feature_id(doc)
        obj = feat.make_verified_boolean(doc, f"Verified{self.OP}", fid, sel[0], sel[1], self.OP)
        if getattr(sel[0], "ViewObject", None):
            sel[0].ViewObject.Visibility = False
        if getattr(sel[1], "ViewObject", None):
            sel[1].ViewObject.Visibility = False
        doc.recompute()
        FreeCAD.Console.PrintMessage(
            f"[VerifiedBRep] {obj.Name} ({self.OP}): CertRC={obj.CertRC}, Vol={obj.ExactVolume:.4f}, "
            f"Faces={obj.VerifiedFaceCount}, Sheets={obj.VerifiedSheetCount}\n"
        )


class _CmdVerifiedFuse(_CmdBooleanBase):
    OP = "Fuse"
    TITLE = "Verified Fuse"
    TIP = "Exact Boolean Fuse (Union) with live 5-part verified x86-64 cert check"


class _CmdVerifiedCut(_CmdBooleanBase):
    OP = "Cut"
    TITLE = "Verified Cut"
    TIP = "Exact Boolean Cut (Difference) with live 5-part verified x86-64 cert check"


class _CmdVerifiedCommon(_CmdBooleanBase):
    OP = "Common"
    TITLE = "Verified Common"
    TIP = "Exact Boolean Common (Intersection) with live 5-part verified x86-64 cert check"


class _CmdVerifyTNPLineage:
    def GetResources(self):
        return {
            "MenuText": "Verify TNP Lineage",
            "ToolTip": "Verify sortedness, lineage, and x86-64 O(log n) toponame_bsearch on selected VerifiedBRep object",
        }

    def IsActive(self):
        return FreeCAD.ActiveDocument is not None and len(FreeCADGui.Selection.getSelection()) >= 1

    def Activated(self):
        ctx = api.get_context()
        for obj in FreeCADGui.Selection.getSelection():
            vsh = api.get_live_shape(obj)
            if vsh is None:
                FreeCAD.Console.PrintWarning(f"[VerifiedBRep] {obj.Name} has no live VerifiedShape.\n")
                continue
            sorted_ok = vsh.check_toponame_sorted_x64(ctx)
            names = vsh.x64_toponames()
            resolved = 0
            for i, key in enumerate(names):
                if vsh.resolve_element_x64(key, ctx) == i:
                    resolved += 1
            lin_ok = True
            if hasattr(obj, "Base") and hasattr(obj, "Tool") and obj.Base and obj.Tool:
                va = api.get_live_shape(obj.Base)
                vb = api.get_live_shape(obj.Tool)
                if va and vb:
                    lin_ok = vsh.verify_lineage_x64(va, vb, int(obj.FeatureID), ctx)
            FreeCAD.Console.PrintMessage(
                f"[VerifiedBRep TNP] {obj.Name}: sorted_x64={sorted_ok}, lineage_x64={lin_ok}, "
                f"bsearch={resolved}/{len(names)} faces resolved via live x86-64.\n"
            )


class _CmdInspectStats:
    def GetResources(self):
        return {
            "MenuText": "Inspect Verified Stats",
            "ToolTip": "Print live verified x86-64 machine code telemetry (PureGprFull + ExactRat)",
        }

    def IsActive(self):
        return True

    def Activated(self):
        ctx = api.get_context()
        _st, tot, dist = ctx.get_stats()
        er = ctx.exact_rat_selftest()
        FreeCAD.Console.PrintMessage(
            f"[VerifiedBRep Stats] total_x64_calls={tot}, distinct_x64_fns={dist}/43, "
            f"exact_rat_selftest={er}/7 | {ctx.stats_string()}\n"
        )


def register_commands() -> None:
    cmds = {
        "VerifiedBRep_CreateBox": _CmdCreateBox(),
        "VerifiedBRep_CreateCylinder": _CmdCreateCylinder(),
        "VerifiedBRep_CreateSphere": _CmdCreateSphere(),
        "VerifiedBRep_Fuse": _CmdVerifiedFuse(),
        "VerifiedBRep_Cut": _CmdVerifiedCut(),
        "VerifiedBRep_Common": _CmdVerifiedCommon(),
        "VerifiedBRep_VerifyTNP": _CmdVerifyTNPLineage(),
        "VerifiedBRep_InspectStats": _CmdInspectStats(),
    }
    for name, cmd in cmds.items():
        if name not in FreeCADGui.listCommands():
            FreeCADGui.addCommand(name, cmd)
