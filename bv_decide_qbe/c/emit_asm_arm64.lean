import LeanQbe.T.Main
import LeanQbe.T.Arm64.Isa
import Kraken.AArch64.Print
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData

set_option autoImplicit false

private def solverGlobals : List String := ["bv_solve_bytes"]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_asm_arm64.lean <out.s>")
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 [] [] 0
      LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.fns
      LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData.hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globls := String.join (solverGlobals.map fun s => s!".globl {s}\n")
  let body := ".p2align 2\n" ++
    String.intercalate "\n" (dirs.map Kraken.AArch64.Print.directive) ++ "\n"
  let asm := ".text\n" ++ globls ++ body ++ ".section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile outPath asm
