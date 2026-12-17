/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepVerify
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitStepVerifyAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
* `step_verify` (`NativeBRepStepVerify.brepStepVerifyImg`, 8 exported validator symbols)
* `step_export` (`NativeBRepStepExport.brepStepExportImg`, 13 exported v2 exporter symbols)

Usage:
  lake env lean --run scripts/EmitStepVerifyAsm.lean [--target step_verify|step_export]
    [--out <file.S>] [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let imgVer := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepVerify.brepStepVerifyImg
  let imgExp := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportImg
  EmitAsmCommon.runMulti "EmitStepVerifyAsm"
    [ { name := "step_verify"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepVerify.brepStepVerifyReal"
        baseSym := "brep_step_verify_img_base"
        bytes := imgVer.text
        entries := imgVer.entries }
    , { name := "step_export"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportReal"
        baseSym := "brep_step_export_img_base"
        bytes := imgExp.text
        entries := imgExp.entries }
    ]
    args
