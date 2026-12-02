import EmitCommon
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

def main (args : List String) : IO Unit :=
  EmitCommon.emitAsmFile
    LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget 0
    [(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]
    LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.fns
    LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData.hints
    ariscaGlobals
    (fun dirs =>
      ".p2align 2\n" ++ String.intercalate "\n" (dirs.map Kraken.AArch64.Print.directive) ++ "\n")
    "usage: emit_arisca_asm_arm64.lean <out.s>" args
