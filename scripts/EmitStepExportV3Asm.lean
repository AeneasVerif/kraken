/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExportV3
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitStepExportV3Asm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepStepExportV3.brepStepV3Img` (15 exported AP214 Ed.3 / AP242 STEP v3 symbols,
`<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitStepExportV3Asm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExportV3.brepStepV3Img
  EmitAsmCommon.runSingle "EmitStepExportV3Asm"
    { name := "step_export_v3"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExportV3.brepStepV3Real"
      baseSym := "brep_step_export_v3_img_base"
      bytes := img.text
      entries := img.entries }
    args
