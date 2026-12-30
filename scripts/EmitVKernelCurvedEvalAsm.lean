/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedEval
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelCurvedEvalAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`NativeBRepVKernelCurvedEval.brepVkCeImg` (`6` exported verified curved Boolean host
evaluation kernel symbols, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitVKernelCurvedEvalAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedEval.brepVkCeImg
  EmitAsmCommon.runSingle "EmitVKernelCurvedEvalAsm"
    { name := "vkernel_curved_eval"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelCurvedEval.brepVkCeReal"
      baseSym := "brep_vkernel_curved_eval_img_base"
      bytes := img.text
      entries := img.entries }
    args
