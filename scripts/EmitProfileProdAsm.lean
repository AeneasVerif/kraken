/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitProfileProdAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd.brepProfileProdImg` (`14` exported pure-GPR
functions; `21` verified functions total, `0` relocations, ELF `.size` directives).

Usage:
  lake env lean --run scripts/EmitProfileProdAsm.lean \
    [--out <file.S>] [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd.brepProfileProdImg
  EmitAsmCommon.runSingle "EmitProfileProdAsm"
    { name := "profile_prod"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfileProd.brepProfileProdReal"
      baseSym := "brep_profile_prod_img_base"
      bytes := img.text
      entries := img.entries }
    args
