/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedBool
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelCurvedBoolAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepVKernelCurvedBool.brepVkCbImg` (`9` exported verified general face-level curved
analytic Boolean kernel symbols, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitVKernelCurvedBoolAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedBool.brepVkCbImg
  EmitAsmCommon.runSingle "EmitVKernelCurvedBoolAsm"
    { name := "vkernel_curved_bool"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedBool.brepVkCbReal"
      baseSym := "brep_vkernel_curved_bool_img_base"
      bytes := img.text
      entries := img.entries }
    args
