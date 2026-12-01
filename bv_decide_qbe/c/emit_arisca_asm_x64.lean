import LeanQbe.T.Main
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData

set_option autoImplicit false

private def ariscaGlobals : List String :=
  [ "bv_solve_bytes_arisca"
  , "arisca_full_solve_and_check_aig"
  , "arisca_full_solve_and_check_bytes"
  , "arisca_check_bytes" ]

private def baExt : List (LeanQbe.T.SigEntry × Nat) :=
  [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_asm_x64.lean <out.s>")
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget 8 baExt [] 0
      LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.fns
      LeanQbe.T.Examples.Bitblast.Build.Amd64.AEmitData.hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globls := String.join (ariscaGlobals.map fun s => s!".globl {s}\n")
  let asm := ".text\n" ++ globls ++ LeanQbe.T.Amd64.toATTAligned dirs ++
    "\n.section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile outPath asm
