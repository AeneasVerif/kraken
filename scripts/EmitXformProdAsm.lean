/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepXformProd
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitXformProdAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepXformProd.brepXformProdImg` (`11` exported pure-GPR
functions / `17` verified functions total, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitXformProdAsm.lean [--out <file.S>] [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepXformProd.brepXformProdImg
  EmitAsmCommon.runSingle "EmitXformProdAsm"
    { name := "xform_prod"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepXformProd.brepXformProdReal"
      baseSym := "brep_xform_prod_img_base"
      bytes := img.text
      entries := img.entries }
    args
