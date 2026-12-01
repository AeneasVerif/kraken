import LeanQbe.T.Main
import LeanQbe.T.Arm64.Isa
import Kraken.AArch64.Print
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData

set_option autoImplicit false

private def ariscaGlobals : List String :=
  [ "bv_solve_bytes_arisca"
  , "arisca_full_solve_and_check_aig"
  , "arisca_full_solve_and_check_bytes"
  , "arisca_check_bytes" ]

private def baExt : List (LeanQbe.T.SigEntry × Nat) :=
  [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw (IO.userError "usage: emit_arisca_asm_arm64.lean <out.s>")
  let (dirs, _) ← match LeanQbe.T.compileModule
      LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0 baExt [] 0
      LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.fns
      LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let globls := String.join (ariscaGlobals.map fun s => s!".globl {s}\n")
  let body := ".p2align 2\n" ++
    String.intercalate "\n" (dirs.map Kraken.AArch64.Print.directive) ++ "\n"
  let asm := ".text\n" ++ globls ++ body ++ ".section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile outPath asm
