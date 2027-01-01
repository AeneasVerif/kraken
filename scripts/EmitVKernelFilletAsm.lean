/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelFilletAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet.brepVkFilletImg` (`12` exported
pure-GPR functions, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitVKernelFilletAsm.lean \
    [--out <file.S>] [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet.brepVkFilletImg
  EmitAsmCommon.runSingle "EmitVKernelFilletAsm"
    { name := "vkernel_fillet"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet.brepVkFilletReal"
      baseSym := "brep_vkernel_fillet_img_base"
      bytes := img.text
      entries := img.entries }
    args
