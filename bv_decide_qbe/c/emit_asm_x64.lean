import LeanQbe.T.Main
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData

set_option autoImplicit false

private def solverGlobals : List String := ["bv_solve_bytes"]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_asm_x64.lean <out.s>")
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 [] [] 0
      LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
      LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globls := String.join (solverGlobals.map fun s => s!".globl {s}\n")
  let asm := ".text\n" ++ globls ++ LeanQbe.T.Amd64.toATTAligned dirs ++
    "\n.section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile outPath asm
