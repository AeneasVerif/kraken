/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticBool
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelAnalyticBoolAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepVKernelAnalyticBool.brepVkAbImg` (18 exported verified 3D curved analytic Boolean
engine symbols, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitVKernelAnalyticBoolAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticBool.brepVkAbImg
  EmitAsmCommon.runSingle "EmitVKernelAnalyticBoolAsm"
    { name := "vkernel_analytic_bool"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticBool.brepVkAbReal"
      baseSym := "brep_vkernel_analytic_bool_img_base"
      bytes := img.text
      entries := img.entries }
    args
