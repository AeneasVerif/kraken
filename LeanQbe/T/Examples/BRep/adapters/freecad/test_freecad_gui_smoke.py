# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Headless GUI smoke test for xvfb-run -a /usr/bin/freecad.
Verifies VerifiedBRepWorkbench loads cleanly, commands register, GUI commands run,
and exits without errors or crashes.
"""
import os
import sys
import traceback

import FreeCAD
import FreeCADGui
from PySide import QtCore


def _run_gui_smoke():
    rc = 0
    try:
        wbs = FreeCADGui.listWorkbenches()
        assert "VerifiedBRepWorkbench" in wbs, f"Workbench missing! Found: {sorted(wbs.keys())}"
        FreeCADGui.activateWorkbench("VerifiedBRepWorkbench")
        active = FreeCADGui.activeWorkbench()
        assert active.__class__.__name__ == "VerifiedBRepWorkbench"

        required_cmds = [
            "VerifiedBRep_CreateBox",
            "VerifiedBRep_CreateCylinder",
            "VerifiedBRep_CreateSphere",
            "VerifiedBRep_Fuse",
            "VerifiedBRep_Cut",
            "VerifiedBRep_Common",
            "VerifiedBRep_VerifyTNP",
            "VerifiedBRep_InspectStats",
        ]
        avail = set(FreeCADGui.listCommands())
        for c in required_cmds:
            assert c in avail, f"Command {c} not registered!"

        doc = FreeCAD.newDocument("GuiSmokeDoc")
        FreeCADGui.runCommand("VerifiedBRep_CreateBox")
        FreeCADGui.runCommand("VerifiedBRep_CreateCylinder")
        box = doc.getObject("VerifiedBox")
        cyl = doc.getObject("VerifiedCylinder")
        assert box is not None and cyl is not None

        FreeCADGui.Selection.clearSelection()
        FreeCADGui.Selection.addSelection(box)
        FreeCADGui.Selection.addSelection(cyl)
        FreeCADGui.runCommand("VerifiedBRep_Cut")
        cut_obj = doc.getObject("VerifiedCut")
        assert cut_obj is not None and cut_obj.Shape.isValid() and cut_obj.CertRC == 1

        FreeCADGui.Selection.clearSelection()
        FreeCADGui.Selection.addSelection(cut_obj)
        FreeCADGui.runCommand("VerifiedBRep_VerifyTNP")
        FreeCADGui.runCommand("VerifiedBRep_InspectStats")

        print(
            f"[GUI_SMOKE_PASS] Workbench=VerifiedBRepWorkbench Commands={len(required_cmds)} "
            f"CutVol={cut_obj.Shape.Volume:.3f} Valid={cut_obj.Shape.isValid()} "
            f"Closed={all(s.isClosed() for s in cut_obj.Shape.Shells)} X64Calls={cut_obj.X64Calls}",
            flush=True,
        )
        FreeCAD.closeDocument(doc.Name)
    except Exception:
        traceback.print_exc()
        rc = 1
    finally:
        sys.stdout.flush()
        sys.stderr.flush()
        if rc != 0:
            os._exit(rc)
        QtCore.QCoreApplication.exit(0)


QtCore.QTimer.singleShot(500, _run_gui_smoke)
