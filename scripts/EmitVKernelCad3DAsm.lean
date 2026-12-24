/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCad3D
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelCad3DAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepVKernelCad3D.brepVkCad3dImg` (16 exported verified constructive 3D Collins CAD
constructor & Gap-4a host-glue symbols, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitVKernelCad3DAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCad3D.brepVkCad3dImg
  EmitAsmCommon.runSingle "EmitVKernelCad3DAsm"
    { name := "vkernel_cad3d"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCad3D.brepVkCad3dReal"
      baseSym := "brep_vkernel_cad3d_img_base"
      bytes := img.text
      entries := img.entries }
    args
