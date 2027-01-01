/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepImport
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitStepImportAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepStepImport.brepStepImportImg` (7 exported ISO 10303-21 STEP importer symbols,
`<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitStepImportAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepImport.brepStepImportImg
  EmitAsmCommon.runSingle "EmitStepImportAsm"
    { name := "step_import"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepImport.brepStepImportReal"
      baseSym := "brep_step_import_img_base"
      bytes := img.text
      entries := img.entries }
    args
