/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticXform
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelAnalyticXformAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepVKernelAnalyticXform.brepVkAxImg` (6 exported verified analytic rigid/mirror transform
and polyhedral-to-analytic promotion symbols, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitVKernelAnalyticXformAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticXform.brepVkAxImg
  EmitAsmCommon.runSingle "EmitVKernelAnalyticXformAsm"
    { name := "vkernel_analytic_xform"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticXform.brepVkAxReal"
      baseSym := "brep_vkernel_analytic_xform_img_base"
      bytes := img.text
      entries := img.entries }
    args
