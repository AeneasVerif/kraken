/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepShellOffset
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitShellOffsetAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepShellOffset.brepShOffImg` (6 exported verified thin-wall shelling, 3D analytic
surface/CSG offset, 2D wire miter offset, and parting-plane face drafting symbols,
`<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitShellOffsetAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepShellOffset.brepShOffImg
  EmitAsmCommon.runSingle "EmitShellOffsetAsm"
    { name := "shell_offset"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepShellOffset.brepShOffReal"
      baseSym := "brep_shell_offset_img_base"
      bytes := img.text
      entries := img.entries }
    args
