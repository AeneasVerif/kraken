/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedSsi
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelCurvedSsiAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedSsi.brepVkSsiImg`
(`8` exported pure-GPR functions out of `30` total, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitVKernelCurvedSsiAsm.lean [--out <file.S>] [--sym-prefix <pfx>]
    [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedSsi.brepVkSsiImg
  EmitAsmCommon.runSingle "EmitVKernelCurvedSsiAsm"
    { name := "vkernel_curved_ssi"
      thmName :=
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedSsi.brepVkSsiReal"
      baseSym := "brep_vkernel_curved_ssi_img_base"
      bytes := img.text
      entries := img.entries }
    args
