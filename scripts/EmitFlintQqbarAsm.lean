/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.Flint.Amd64.NativeFlintQqbar.Lit
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitFlintQqbarAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from
`LeanQbe.T.Examples.Flint.Amd64.NativeFlintQqbar.flintQqbarImg` (`18` exported
verified FLINT `qqbar` / `acb` algebraic-number symbols over all `289` internal
functions, `<= std3`, `0 sorry`, `0` relocations).

Usage:
  lake env lean --run scripts/EmitFlintQqbarAsm.lean [--out <file.S>]
    [--sym-prefix <pfx>] [--stats]
-/

def main (args : List String) : IO UInt32 :=
  let img := LeanQbe.T.Examples.Flint.Amd64.NativeFlintQqbar.flintQqbarImg
  EmitAsmCommon.runSingle "EmitFlintQqbarAsm"
    { name := "flint_qqbar"
      thmName := "LeanQbe.T.Examples.Flint.Amd64.NativeFlintQqbar.flintQqbarReal"
      baseSym := "flint_qqbar_img_base"
      bytes := img.text
      entries := img.entries }
    args
