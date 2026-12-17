/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepPolyBoolTotal
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitPolyBoolTotalAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepPolyBoolTotal.brepPolyBoolTotalImg`
(`15` exported pure-GPR functions, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitPolyBoolTotalAsm.lean [--out <file.S>] [--sym-prefix <pfx>]
    [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepPolyBoolTotal.brepPolyBoolTotalImg
  EmitAsmCommon.runSingle "EmitPolyBoolTotalAsm"
    { name := "poly_bool_total"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepPolyBoolTotal.brepPolyBoolTotalReal"
      baseSym := "brep_poly_bool_total_img_base"
      bytes := img.text
      entries := img.entries }
    args
