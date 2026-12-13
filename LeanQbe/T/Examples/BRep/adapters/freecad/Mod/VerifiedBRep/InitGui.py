# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""FreeCAD 1.1.3 GUI Workbench registration for VerifiedBRepWorkbench."""
import FreeCAD
import FreeCADGui


class VerifiedBRepWorkbench(FreeCADGui.Workbench):
    MenuText = "Verified B-Rep"
    ToolTip = "Kernel-Verified Exact Algebraic B-Rep (x86-64 Certified + TNP Immune)"

    def Initialize(self):
        import verified_brep_commands

        verified_brep_commands.register_commands()
        self.prim_cmds = [
            "VerifiedBRep_CreateBox",
            "VerifiedBRep_CreateCylinder",
            "VerifiedBRep_CreateSphere",
        ]
        self.bool_cmds = [
            "VerifiedBRep_Fuse",
            "VerifiedBRep_Cut",
            "VerifiedBRep_Common",
            "VerifiedBRep_VerifyTNP",
            "VerifiedBRep_InspectStats",
        ]
        self.appendToolbar("Verified B-Rep", self.prim_cmds + self.bool_cmds)
        self.appendMenu("Verified B-Rep", self.prim_cmds + self.bool_cmds)
        FreeCAD.Console.PrintMessage("[VerifiedBRepWorkbench] Initialized successfully.\n")

    def Activated(self):
        FreeCAD.Console.PrintMessage("[VerifiedBRepWorkbench] Activated.\n")

    def Deactivated(self):
        pass

    def GetClassName(self):
        return "Gui::PythonWorkbench"


FreeCADGui.addWorkbench(VerifiedBRepWorkbench())
