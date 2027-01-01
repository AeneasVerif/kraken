/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitVKernelSsiTraceAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace.brepVkStImg`
(`6` exported pure-GPR functions out of `19` total, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitVKernelSsiTraceAsm.lean [--out <file.S>] [--sym-prefix <pfx>]
    [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace.brepVkStImg
  EmitAsmCommon.runSingle "EmitVKernelSsiTraceAsm"
    { name := "vkernel_ssi_trace"
      thmName :=
        "LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace.brepVkStReal"
      baseSym := "brep_vkernel_ssi_trace_img_base"
      bytes := img.text
      entries := img.entries }
    args
